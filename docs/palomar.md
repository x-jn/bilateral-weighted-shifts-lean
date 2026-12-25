# Palomar comparison and local verification

Jianuo Xu · *Every bilateral weighted shift has a nontrivial hyperinvariant subspace*

The comparison covers **six statements**. The first two express the same Hilbert-space consequence in two coordinate systems. The [paper](../paper/main.tex), the full Lean development and the comparison have different scopes. The [coverage table](coverage.tsv) tracks the wider development.

## Release fields

| Field | Value |
|---|---|
| Repository | `x-jn/bilateral-weighted-shifts-lean` |
| Commit | The full Git ID reported by `git rev-parse v1.0.0^{commit}` for release v1.0.0 |
| Project directory | `lean` |
| Comparator configuration | `lean/comparator.json` |
| Formalization metadata | `lean/formalization.yaml` |
| Existing Palomar ID | Leave blank for a first registration |
| License | `CC-BY-4.0`, detected from the single root [LICENSE](../LICENSE) |

Both configuration paths are relative to the repository root. A normal submission needs a publicly accessible repository and the selected commit. The verification command performs no registration, publication or permission change. Use the full commit ID to reproduce a registration.

## What the six statements say

Each suffix below names one `BWSRegistry` theorem in both [Challenge](../lean/Challenge.lean) and [Solution](../lean/Solution.lean). The right column identifies the previously proved theorem. For each of the four shift statements, **one** closed complex subspace, different from zero and the entire space, is quantified before **every** bounded linear operator in the commutant. Each such operator sends every vector of the subspace into that same subspace.

| Suffix | Source and scope | Implementation |
|---|---|---|
| `shields_question_23` | Sections 1 and 8, Theorem 3 on complex ℓ²(ℤ). A nonzero bounded shift satisfies `(Tx)(n+1) = a(n)x(n)` on every vector. Individual scalar weights may vanish. No positive lower bound or invertibility is assumed. | [`TI.shields_question_23`](../lean/TranslationInvariant.lean) |
| `hilbert_weighted_shift_hyperinvariant` | Theorem 3 with a ℤ-indexed orthonormal basis of any complex Hilbert space. The nonzero bounded operator shifts the basis by arbitrary complex weights. | [`TI.hilbert_weighted_shift_hyperinvariant`](../lean/Extensions.lean) |
| `exists_pair_exact` | Theorem 1, Sections 1 and 2. For every real φ on ℤ whose increments have absolute value at most L, two complex sequences satisfy f(0) = y(0) = 1. The bounds are K exp(φ(0) − φ(n))/(1+n²) and K exp(φ(n) − φ(0))/(1+n²), with K = √11 exp(8(L+2)). For every integer m the sum of f(n)y(n+m) converges absolutely to zero, with no conjugation. | [`TI.exists_pair_exact`](../lean/TranslationInvariant.lean) |
| `gbws_hyperinvariant` | Theorem 3. Assume unit vectors in a complex Banach space have dense linear span and uniformly bounded biorthogonal functionals. A nonzero bounded scalar shift on this system has a nontrivial closed hyperinvariant subspace. | [`TI.gbws_hyperinvariant`](../lean/Extensions.lean) |
| `finite_multiplicity_hyperinvariant` | Theorem 4, Section 4. For a finite-dimensional complex normed fibre V and 1 ≤ p ≤ ∞, assume a nonzero bounded T on ℓᵖ(ℤ,V) satisfies the operator-weight equation on every vector and coordinate. Then T has a nontrivial closed hyperinvariant subspace. This includes p = ∞, where finite support need not be dense. Linear maps on V are automatically continuous. | [`TI.finite_multiplicity_hyperinvariant`](../lean/Extensions.lean) |
| `lcg_left_action` | Theorem 5 in operator form. A nontrivial locally compact Hausdorff group has regular left Haar measure μ. A positive Borel weight w has upper and positive lower bounds on compact sets and a finite ratio bound for each left translation. For 1 ≤ p < ∞, bounded translations on Lᵖ(G,wᵖ dμ) act as F(s⁻¹x) almost everywhere, satisfy the norm bounds and group law, and map one nonzero proper closed subspace onto itself. | [`TI.lcg_left_action`](../lean/Extensions.lean) |

The group result concerns the translations themselves. There is no general claim about arbitrary bounded operators or infinite-dimensional fibres. Corollary 6 and Remarks 14 and 15 are outside the six targets. Their conditional deductions use respectively the intersection consequence of Esterle–Volberg Theorem 5.8, Cartwright–Levinson for continuous densities and Esterle–Volberg Theorem 6.1. Section 8 and the [proof audit report](verification.md) describe these external inputs.

## Versions, attribution and review

The [initial commit](https://github.com/x-jn/bilateral-weighted-shifts-lean/commit/315dea7833d1aff1ccfa4ed77cc3a41a4f7a6c6b) (`315dea7833d1aff1ccfa4ed77cc3a41a4f7a6c6b`) contains the paper, the 14 original proof modules, the declaration tables and the repository-wide license. The audit report describes the scope of that development.

An agent who authored neither interface compared the six statements preserved at `6d623812835985a376f9fc9f4357505de490035b` with the manuscript, the original Lean statements, the relevant definitions and the proof applications. The reviewer found no discrepancy in hypotheses, quantifiers, bounds or conclusions. The verifier pins the reviewed source bytes. A change in those files requires renewed review. The [metadata](../lean/formalization.yaml) records the author's tool disclosures and the review scope. This was an agent review. No human peer review or registry decision is claimed.

[How to submit](https://palomar-registry.org/how-to-submit) and the following public materials were checked on 25 December 2026.

| Material | Revision |
|---|---|
| [PalomarPolicy](https://github.com/PalomarRegistry/PalomarPolicy/blob/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f/CONTRIBUTING.md) | `248e2df9927bb3af9d2c7f6fa92f31b62dbd559f` |
| [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh) | `40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6` |
| [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) | `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` |
| [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e) | `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` |

The pinned policy admits Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). The Mathlib v4.37.1 checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` selects that same toolchain. The [manifest](../lean/lake-manifest.json) fixes Mathlib and its eight transitive packages. The checker revision file selects no replacement for this release.

## Local test record

A fresh, detached checkout tested the proofs, interfaces and dependency lock reproduced in this release. No previously compiled project modules were present. The results below describe those local tests. Each full run writes its own commit and tree to `result.json` outside the repository.

| Check | Observed result |
|---|---|
| Reference run | The unmodified paper revision was rechecked independently. Its 14 modules, 336 declaration rows and all six export checks passed. |
| macOS proof audit | All 336 original types and axiom lists matched both the table and the independent reference run. Six additional Solution theorems passed kernel type comparison with TI and transitive axiom checks. All 15 proof modules replayed. |
| macOS export | All 342 named roots were present. Lean, leanchecker-paranoid, lean4lean, NanoDa, con-leche and con-ron accepted the same closed export. The count includes definitions and structures. |
| Challenge | 113 lines, 6,215 UTF-8 bytes, one direct public import of Mathlib. All six specification types matched. The six intentional proof holes belong only to Challenge. An independent import traversal found 2,096 toolchain and 9,211 locked package modules, with no project imports. |
| Metadata and repository | All 16 Lean headers, both schema checks, the Palomar metadata and source checks, the exact configuration and the SPDX check passed. The public Mathlib release tag and its eight transitive pins matched the local dependency tree. |
| Linux Comparator | Lake reported `sandboxed = true`. Both builds and exports, statement comparison and the axiom check succeeded for the exact six names. The sole permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. |
| Kernel results | Lean default, con-ron and NanoDa each reported success on the Solution export. The con-ron receipt read `con-ron: accepted 57477 declarations (--verified)`. This counts dependencies in the export. |
| Optional rendering | The local [pinned Verso source](https://github.com/PalomarRegistry/verso/tree/df1f1b371ac1dddb9f817ac91e54f4745ab6e0df) generated a page for all six statements. The official sanitation and artifact checks passed. The kernel-notation signatures from the two platforms agreed. |
| Paper | The ZIP contained only `main.tex` at its root. Its bytes matched the paper source. A fresh pdfLaTeX build reproduced the 12-page PDF with stable references. The paper, PDF and ZIP retained their original digests. |

The following SHA-256 digests identify the exports from that run. The macOS export includes all named proof roots. The two Linux exports include the six comparison targets and their respective dependencies.

| Export | SHA-256 |
|---|---|
| macOS proof audit | `4272093e48499bc02dd5a73a7698b55047cfcff5fd485722688169f633f44416` |
| Linux Challenge | `bfe1b998ebb1ca75828b1886c7b24a27a3a5757a8fd5b353ddcce7ff2862cef2` |
| Linux Solution | `dee03c6bb2f670afc09bfa22843eae561d6cd1b1282a5274fd41044d9b2337fa` |

### Negative controls

Each change was made in a separate disposable copy of the comparison files. Both sandboxed negative comparisons resolved dependencies, built and exported both modules successfully. Neither returned a successful verdict.

* Replacing `M ≠ ⊤` by `M = ⊤` in the coordinate theorem caused `compare_statements` to reject `BWSRegistry.shields_question_23`.
* Removing `BWSRegistry.finite_multiplicity_hyperinvariant` from the list caused the ordered inventory check to identify the omission.
* Replacing the first Solution proof with `sorry` caused `audit.py --check-solution` to reject `sorryAx`. The separate Comparator run accepted the statement comparison and then rejected the same axiom at `check_axioms`.

Each rejection returned exit code 1. Another 22 isolated tests exercised malformed inputs and missing, skipped or contradictory receipts. The unmodified candidate was checked again. No changed fixture is part of the project.

## Reproduction

Run from a clean checkout on macOS. Build products under `lean/.lake` are ignored. Choose a new output directory outside Git. This command runs all stages after the one-time setup below.

```sh
export LEAN_NUM_THREADS=2
run_dir=$(mktemp -d)
./scripts/verify-palomar.sh --out "$run_dir/report"
git status --short
```

A successful full run writes `result.json` with `scope` equal to `full-local` and the exact commit and tree. It also writes `static.json`, `declarations.json` and `linux.json`. The last file contains the actual Lake JSON report, checker versions and binary digests, and both export receipts. The full command exits with an error if Lima is unavailable. Use `--static` for the source and metadata checks, or `--macos` for the host checks including the paper. These are explicitly partial runs. The Linux stage can be run separately in the guest as `./scripts/verify-palomar.sh --linux > ../linux.json` from a fresh Git archive with no `.lake`. It expects the pinned toolchain on `PATH`.

### Host tools

The test host was Apple silicon running macOS 27.2.1. Install Git, Bash, elan, Lean 4.37.1, Python 3.11 or later, Ruby with Bundler 2.7.2 and Lima. Reference versions were Python 3.12.16, Ruby 3.4.5 and Lima 2.3.2. The paper check uses pdfLaTeX, `kpsewhich`, Poppler `pdfinfo` and `pdftotext`. See the earlier [TeX environment](verification.md) for byte-for-byte PDF reproduction. The setup below uses a separate cache and the frozen PalomarSubmission Gemfile.lock, which pins Licensee 10.0.0.

```sh
tools=$(mktemp -d)
export PALOMAR_UPSTREAM="$tools/upstream"
mkdir "$PALOMAR_UPSTREAM"
fetch_palomar_source() {
  dest="$PALOMAR_UPSTREAM/$2"
  git init -q "$dest" &&
  git -C "$dest" -c credential.helper= fetch -q --no-tags --depth=1 \
    "https://github.com/$1/$2.git" "$3" &&
  git -C "$dest" checkout -q --detach "$3"
}
fetch_palomar_source PalomarRegistry PalomarPolicy 248e2df9927bb3af9d2c7f6fa92f31b62dbd559f
fetch_palomar_source PalomarRegistry PalomarTemplate 40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6
fetch_palomar_source PalomarRegistry PalomarSubmission e6254aed82dfc3bace3b4a7109c2c29a1cca56e8
fetch_palomar_source mathlib-initiative formalization.yaml 99c678e569c7c4c0772db297c5ddd5e4c9b6322e
python3.12 -m venv "$tools/venv"
export PALOMAR_PYTHON="$tools/venv/bin/python"
"$PALOMAR_PYTHON" -m pip install PyYAML==6.0.3 jsonschema==4.25.1 \
  attrs==26.1.0 jsonschema-specifications==2025.9.1 referencing==0.37.0 \
  rpds-py==2026.12.2 typing-extensions==4.16.0
export BUNDLE_GEMFILE="$PALOMAR_UPSTREAM/PalomarSubmission/Gemfile"
export BUNDLE_PATH="$tools/gems" BUNDLE_FROZEN=true BUNDLE_APP_CONFIG="$tools/bundle"
bundle _2.7.2_ install
export PALOMAR_BUNDLE="$(command -v bundle)"
```

### Local Linux guest

Use an isolated, plain, unmounted Lima guest without SSH agent forwarding or imported user keys. The following setup uses the tested Debian 13 ARM64 image and the official Lean release. On a machine with an existing matching guest, set the two `PALOMAR_` variables to its name and Lean bin directory. All package installation below takes place inside the disposable guest.

```sh
export LIMA_HOME="$(cd "$(mktemp -d /tmp/bws-lima.XXXXXXXX)" && pwd -P)"
export PALOMAR_LIMA_VM=bws-lean
export PALOMAR_LEAN_BIN=/home/reviewer/lean-4.37.1-linux_aarch64/bin
cat > "$tools/bws-lean.yaml" <<'YAML'
minimumLimaVersion: 2.0.0
vmType: vz
arch: aarch64
cpus: 6
memory: 11GiB
disk: 105GiB
images:
- location: "https://cloud.debian.org/images/cloud/trixie/20261217-2695/debian-13-genericcloud-arm64-20261217-2695.qcow2"
  arch: "aarch64"
  digest: "sha512:d9edec26f04bb196caa6d49e351be5b2b1e34db01cfb954b4a70da605b4c64e2128b7520c8ca25e226da2c504ca56c35df186c3ee62368aa62b5a615c283135c"
mounts: []
plain: true
ssh:
  loadDotSSHPubKeys: false
  forwardAgent: false
  forwardX11: false
containerd:
  system: false
  user: false
propagateProxyEnv: false
user:
  name: reviewer
  home: /home/reviewer
  shell: /bin/bash
YAML
limactl start --tty=false "$tools/bws-lean.yaml"
limactl shell --workdir /home/reviewer "$PALOMAR_LIMA_VM" bash -se <<'GUEST'
sudo -n apt-get update
sudo -n env DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
  git curl ca-certificates bubblewrap zstd unzip xz-utils python3 binutils file time util-linux openssl
archive=lean-4.37.1-linux_aarch64.tar.zst
curl -fLsS --retry 3 "https://github.com/leanprover/lean4/releases/download/v4.37.1/$archive" -o "$archive"
echo "58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f  $archive" | sha256sum -c -
tar --zstd -xf "$archive"
GUEST
```

Run the full command above in the same shell. Stop this guest with `limactl stop "$PALOMAR_LIMA_VM"` when finished. Only a verified Git archive enters the VM during the comparison. Public package sources are fetched at the nine locked revisions. The Linux Mathlib cache is populated there. The check requires an ordinary user and tests user and network namespaces and `bwrap` before starting.

### What the command checks

1. The complete archive is compared with the working tree. The pinned submission helpers check paths, source headers, sizes, preservability, manifest, metadata, allowed Comparator configuration and SPDX detection. Both upstream JSON Schemas are resolved locally. Lean parses every header with `--deps-json`. The project also enforces the exact ordered target list and permits only four configuration keys.
2. `./scripts/verify.sh --report "$report"` uses a fresh external report. It rebuilds the default proof targets and checks each original type and axiom list against [declarations.tsv](declarations.tsv). A separate importer checks that each new theorem belongs to Solution, has the corresponding TI type by kernel definitional equality and has the same transitive axioms. The module replay includes private lemmas. The closed proof export must actually contain each named root.
3. `lake build Challenge` and `lake build Solution` run separately in `lean/`. Another fresh importer checks the Challenge declaration kinds, types, proof bodies, imports, `#check` results and `#print axioms`. Only the six specified Challenge theorem bodies may use `sorry`. Challenge is absent from all proof imports and proof replays. `./scripts/package-hexagon.sh --check` checks the preserved paper files.
4. The Linux stage writes a temporary copy of the configuration, adding the bundled `con-ron` and `nanoda_bin` paths. It runs `lake comparator --config "$config" --json` in `lean/`. Read-only handles retain Lake's two temporary exports long enough to count actual theorem records, inspect axioms and hash the exact bytes after the process exits. Lake checks the types across the independent exports, then passes the same Solution export to all three kernels. Each step and kernel needs its own success record. The official outcome helpers also check the two external checker receipts.

The local command requires all three successes. The [pinned checker policy](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/kernel_outcomes.py) distinguishes an advisory NanoDa capacity issue from a rejection. Local ARM64 verification does not reproduce the registry's hosted hardware, remote provenance checks, resource controls, editorial review or acceptance decision.
