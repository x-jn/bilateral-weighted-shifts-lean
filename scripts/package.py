"""Package main.tex and compile the bytes extracted from the actual submission ZIP."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from zipfile import ZipFile, ZipInfo, ZIP_STORED

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "main.tex"
PDF = ROOT / "paper" / "paper.pdf"
ZIP = ROOT / "dist" / "bilateral-weighted-shifts-hexagon.zip"
TITLE = "Every bilateral weighted shift has a nontrivial hyperinvariant subspace"
AUTHOR = "Jianuo Xu"
MIB = 1024 * 1024
LABELS = ("thm:pair cor:lp thm:gbws thm:matrix thm:group cor:EV lem:move lem:main "
          "rem:k rem:real prop:orbit rem:kappa rem:scalars rem:limits rem:countable "
          "rem:unicellular rem:infinite thm:root cor:log cor:means cor:HP rem:moving "
          "thm:single thm:banach cor:division thm:density thm:mult").split()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def create(archive):
    # A fixed timestamp and a stored member give an identical ZIP across zlib releases.
    entry = ZipInfo("main.tex", date_time=(2026, 12, 26, 0, 0, 0))
    entry.create_system = 3
    entry.external_attr = (stat.S_IFREG | 0o644) << 16
    with ZipFile(archive, "x", compression=ZIP_STORED) as bundle:
        bundle.writestr(entry, TEX.read_bytes())


def extract(archive, directory):
    require(not archive.is_symlink() and archive.is_file(), "invalid archive path")
    size = archive.stat().st_size
    require(size <= 100 * MIB, "archive exceeds 100 MiB")
    with ZipFile(archive) as bundle:
        require(bundle.namelist() == ["main.tex"], "expected exactly one root file")
        member = bundle.infolist()[0]
        require(member.orig_filename == "main.tex" and not bundle.comment
                and not member.extra and not member.comment, "unexpected ZIP metadata")
        require(stat.S_ISREG(member.external_attr >> 16) and not member.flag_bits & 1,
                "not a regular unencrypted file")
        require(size + member.file_size <= 250 * MIB, "combined size exceeds 250 MiB")
        require(member.file_size == TEX.stat().st_size and bundle.testzip() is None, "bad size or CRC")
        directory.mkdir()
        target = Path(bundle.extract(member, directory))
    require(target == directory / "main.tex" and not target.is_symlink()
            and target.read_bytes() == TEX.read_bytes(), "extracted source differs")
    print(f"ZIP {size} bytes, expanded {target.stat().st_size} bytes, source identical.")


def run(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, errors="replace")
    if result.returncode:
        print(result.stdout[-4000:], file=sys.stderr)
        result.check_returncode()
    return result.stdout


def compile_tex(directory):
    env = {"PATH": os.environ["PATH"], "HOME": str(directory.parent),
           "TZ": "UTC", "LC_ALL": "C", "SOURCE_DATE_EPOCH": "1798243200",
           "FORCE_SOURCE_DATE": "1", "openin_any": "p", "openout_any": "p",
           "TEXMFHOME": str(directory.parent / "empty")}
    command = ["pdflatex", "-recorder", "-no-shell-escape", "-interaction=nonstopmode",
               "-halt-on-error", "-file-line-error", "main.tex"]
    if sys.platform == "darwin":
        command = ["/usr/bin/sandbox-exec", "-p",
                   "(version 1) (allow default) (deny network*)", *command]
    print(run(["pdflatex", "--version"], directory, env).splitlines()[0])
    previous = None
    for count in range(1, 7):
        run(command, directory, env)
        log = (directory / "main.log").read_text(errors="replace")
        state = [(directory / name).read_bytes() for name in ("main.aux", "main.out")]
        if state == previous and not re.search(r"Rerun (?:to|LaTeX)|run LaTeX again|Label\(s\) may have changed", log):
            break
        previous = state
    else:
        raise RuntimeError("cross-references did not stabilize")
    defects = re.findall(r"^.*(?:[Ww]arning:|pdfTeX warning|Overfull|Underfull|Missing character:|"
                         r"undefined references|multiply defined|^!).*$", log, re.M)
    require(not defects, "\n".join(defects))
    print(f"Cross-references stable after {count} runs. No layout or font diagnostics.")
    # Accept inputs from the installation and the extracted file's own auxiliary data.
    trees = []
    for var in ("TEXMFROOT", "TEXMFDIST", "TEXMFSYSVAR", "TEXMFSYSCONFIG", "TEXMFLOCAL"):
        value = run(["kpsewhich", "--var-value=" + var], directory, env).strip()
        if value and Path(value).is_absolute() and value != "/":
            trees.append(Path(value).resolve())
    for line in (directory / "main.fls").read_text().splitlines():
        if line.startswith("INPUT "):
            item = (directory / line[6:]).resolve()
            if item.parent == directory and item.name in {"main.tex", "main.aux", "main.out"}:
                continue
            require(ROOT not in item.parents and any(t in item.parents for t in trees),
                    f"unexpected TeX input {item}")
    return env


def inspect(directory, env):
    info = run(["pdfinfo", "main.pdf"], directory, env)
    fields = dict(re.findall(r"^([^:\n]+):[ \t]*(.*)$", info, re.M))
    require(fields.get("Author") == AUTHOR and fields.get("Title") == TITLE, "wrong PDF metadata")
    pages = int(fields["Pages"])
    source = (directory / "main.tex").read_text()
    require(re.findall(r"\\author\{([^}]+)\}", source) == [AUTHOR], "wrong author in source")
    require(r"\date{Version 3, 26 December 2026}" in source, "revision or date mismatch")
    aux = (directory / "main.aux").read_text()
    nums = re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}", aux, re.M)
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", source)
    require(len(labels) == len(set(labels)) and sorted(labels) == sorted(t[0] for t in nums)
            and set(refs) <= set(labels), "missing or duplicate label")
    require(all(1 <= int(pg) <= pages for _, _, pg in nums), "invalid page reference")
    items = [(key, n) for key, n, _ in nums if key.split(":")[0] in {"thm","cor","lem","rem","prop"}]
    require(items == [(key, str(i)) for i, key in enumerate(LABELS, 1)], f"wrong numbering {items}")
    bib = re.findall(r"\\bibitem\{([^}]+)\}", source)
    cited = {key.strip() for keys in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", source)
             for key in keys.split(",")}
    require(set(bib) == cited and len(bib) == len(cited)
            and re.findall(r"^\\bibcite\{([^}]+)\}", aux, re.M) == bib, "bibliography mismatch")
    text = run(["pdftotext", "-layout", "main.pdf", "-"], directory, env)
    body = " ".join(text.split())
    require((TITLE + " " + AUTHOR).upper() in body.upper(), "wrong printed title or byline")
    require(all(t in body for t in ("Abstract.", "Formal verification", "References"))
            and not re.search(r"\?\?|\ufffd|\b(?:peer.reviewed|candidate|draft)\b|/(?:Users|home|tmp|private)/",
                              body, re.I), "check extracted PDF text")
    boxes = ET.fromstring(run(["pdftotext", "-bbox", "main.pdf", "-"], directory, env))
    page_boxes = boxes.findall(".//{*}page")
    require(len(page_boxes) == pages, "unexpected page count")
    for i, page in enumerate(page_boxes, 1):
        words = page.findall(".//{*}word")
        require(words and any(w.text == str(i) for w in words), f"missing page number {i}")
        for word in words:
            require(18 < float(word.get("xMin")) <= float(word.get("xMax")) < float(page.get("width")) - 18
                    and 18 < float(word.get("yMin")) < float(word.get("yMax")) < float(page.get("height")) - 18,
                    f"text outside safe page bounds on page {i}: {word.text}")
    print(f"Checked {pages} pages, {len(LABELS)} numbered results, {len(labels)} labels and {len(bib)} references.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="test the committed ZIP and compare a new PDF without replacing files")
    args = parser.parse_args()
    for path in (TEX, PDF, ZIP):
        require(not path.is_symlink() and path.parent.resolve() == path.parent, "unexpected symlink")
    with tempfile.TemporaryDirectory(prefix="shift-paper-") as scratch:
        base = Path(scratch).resolve()
        require(ROOT not in base.parents and base != ROOT, "use a temporary directory outside the project")
        directory = base / "unpacked"
        fresh = base / ZIP.name
        create(fresh)
        if args.check:
            require(fresh.read_bytes() == ZIP.read_bytes(), "committed ZIP differs from a fresh build")
        extract(ZIP if args.check else fresh, directory)
        env = compile_tex(directory)
        inspect(directory, env)
        result = directory / "main.pdf"
        if args.check:
            require(sha(result) == sha(PDF), "PDF bytes differ, check the TeX distribution and versions")
        else:
            ZIP.parent.mkdir(exist_ok=True)
            shutil.copyfile(fresh, ZIP)
            shutil.copyfile(result, PDF)
            require(sha(ZIP) == sha(fresh) and sha(PDF) == sha(result), "copy verification failed")
        for path in (TEX, ZIP, PDF):
            print(f"{sha(path)}  {path.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
