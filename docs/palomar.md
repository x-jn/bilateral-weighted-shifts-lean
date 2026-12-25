# Palomar comparison and local verification

Jianuo Xu · *Every bilateral weighted shift has a nontrivial hyperinvariant subspace*

The comparison covers **nine statements**. The first two express the same Hilbert-space consequence in two coordinate systems. The [paper](../paper/main.tex), the full Lean development and the comparison have different scopes. The [coverage table](coverage.tsv) tracks the wider development.

## Release fields

| Field | Value |
|---|---|
| Repository | `x-jn/bilateral-weighted-shifts-lean` |
| Commit | Full 40-character Git ID of the revision under review, reported by `git rev-parse HEAD` |
| Project directory | `lean` |
| Comparator configuration | `lean/comparator.json` |
| Formalization metadata | `lean/formalization.yaml` |
| Existing Palomar ID | Use the registered ID of the preceding version for an update |
| License | `CC-BY-4.0`, detected from the single root [LICENSE](../LICENSE) |

Both configuration paths are relative to the repository root. A normal submission needs a publicly accessible repository and the selected commit. The verification command performs no registration, publication or permission change. Use the full commit ID to reproduce a registration.

## What the nine statements say

Each suffix below names one `BWSRegistry` theorem in both [Challenge](../lean/Challenge.lean) and [Solution](../lean/Solution.lean). The right column identifies the previously proved theorem. For each hyperinvariance conclusion, **one** closed linear subspace over the indicated field, different from zero and the entire space, is quantified before **every** bounded linear operator in the commutant. Each such operator sends every vector of the subspace into that same subspace.

| Suffix | Source and scope | Implementation |
|---|---|---|
| `shields_question_23` | Sections 1 and 8, Theorem 3 on complex ℓ²(ℤ). A nonzero bounded shift satisfies `(Tx)(n+1) = a(n)x(n)` on every vector. Individual scalar weights may vanish. No positive lower bound or invertibility is assumed. | [`TI.shields_question_23`](../lean/TranslationInvariant.lean) |
| `hilbert_weighted_shift_hyperinvariant` | Theorem 3 with a ℤ-indexed orthonormal basis of any complex Hilbert space. The nonzero bounded operator shifts the basis by arbitrary complex weights. | [`TI.hilbert_weighted_shift_hyperinvariant`](../lean/Extensions.lean) |
| `exists_pair_exact` | Theorem 1, Sections 1 and 2. For every real φ on ℤ whose increments have absolute value at most L, two complex sequences satisfy f(0) = y(0) = 1. The bounds are K exp(φ(0) − φ(n))/(1+n²) and K exp(φ(n) − φ(0))/(1+n²), with K = √11 exp(8(L+2)). For every integer m the sum of f(n)y(n+m) converges absolutely to zero, with no conjugation. | [`TI.exists_pair_exact`](../lean/TranslationInvariant.lean) |
| `gbws_hyperinvariant` | Theorem 3. Assume unit vectors in a complex Banach space have dense linear span and uniformly bounded biorthogonal functionals. A nonzero bounded scalar shift on this system has a nontrivial closed hyperinvariant subspace. | [`TI.gbws_hyperinvariant`](../lean/Extensions.lean) |
| `finite_multiplicity_hyperinvariant` | Theorem 4, Section 4. For a finite-dimensional complex normed fibre V and 1 ≤ p ≤ ∞, assume a nonzero bounded T on ℓᵖ(ℤ,V) satisfies the operator-weight equation on every vector and coordinate. Then T has a nontrivial closed hyperinvariant subspace. This includes p = ∞, where finite support need not be dense. Linear maps on V are automatically continuous. | [`TI.finite_multiplicity_hyperinvariant`](../lean/Extensions.lean) |
| `lcg_left_action` | Theorem 5 in operator form. A nontrivial locally compact Hausdorff group has regular left Haar measure μ. A positive Borel weight w has upper and positive lower bounds on compact sets and a finite ratio bound for each left translation. For 1 ≤ p < ∞, bounded translations on Lᵖ(G,wᵖ dμ) act as F(s⁻¹x) almost everywhere, satisfy the norm bounds and group law, and map one nonzero proper closed subspace onto itself. | [`TI.lcg_left_action`](../lean/Extensions.lean) |
| `real_finite_multiplicity_hyperinvariant` | Remark 13. Theorem 4 for real normed fibres of finite dimension with no invertibility hypothesis. | [`TI.real_finite_multiplicity_hyperinvariant`](../lean/FibreResults.lean) |
| `finite_multiplicity_similarity` | Remark 13. Pointwise invertible weight products on a nonzero finite-dimensional real or complex fibre. The pairing condition at lag zero gives a uniform bound on condition numbers and an explicit bounded diagonal similarity. | [`TI.finite_multiplicity_similarity`](../lean/FibreResults.lean) |
| `finite_rank_hyperinvariant` | Remark 17. A real or complex Banach fibre of any dimension and a nonzero bounded finite-rank operator with uniformly bounded conjugates under the invertible products. The shift has a nontrivial closed hyperinvariant subspace. | [`TI.finite_rank_hyperinvariant`](../lean/FibreResults.lean) |

For all three new targets, the shift formula holds on every vector, also for p = ∞. In the last two targets the products satisfy Wₙ₊₁ = Aₙ Wₙ, with two-sided inverses Rₙ. We allow an arbitrary invertible initial product. This includes W₀ = I. In particular Aₙ = Wₙ₊₁ Rₙ is individually invertible. Its inverse need not be uniformly bounded in n. In the last target the nonzero finite-rank operator excludes the zero fibre, so the coordinate identity forces T ≠ 0.

The group result concerns the translations themselves. There is no general claim about arbitrary bounded operators or infinite-dimensional fibres. Corollary 6 and Remarks 14 and 15 are outside the nine targets. Their conditional deductions use respectively the intersection consequence of Esterle–Volberg Theorem 5.8, Cartwright–Levinson for continuous densities and Esterle–Volberg Theorem 6.1. Section 8 and the [proof audit report](verification.md) describe these external inputs.

## Versions, attribution and review

The [earlier release](https://github.com/x-jn/bilateral-weighted-shifts-lean/tree/d831ca40aeacc04fefe71bdad2f018b47415b20d) supplies the first six targets. The present version adds three and includes the revised [manuscript](../paper/main.tex). The nine types in Challenge use Mathlib only. Each theorem in Solution applies the named TI result in this repository. The first 336 declaration rows and the original 14 TI source files remain unchanged.

A Codex agent who did not write the comparison interfaces checked all nine signatures and their proof applications. This reviewer contributed the finite-image and vector-functional lemmas. The review checked the fields, quantifiers, coordinate identities, endpoints, normalization and direction of the similarity map. The [metadata](../lean/formalization.yaml) records agent involvement, the source digest and the scope of the review. This is not human peer review. Any registry verification applies to its recorded commit and target list.

[How to submit](https://palomar-registry.org/how-to-submit) and the following public materials were checked on 25 December 2026.

| Material | Revision |
|---|---|
| [PalomarPolicy](https://github.com/PalomarRegistry/PalomarPolicy/blob/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f/CONTRIBUTING.md) | `248e2df9927bb3af9d2c7f6fa92f31b62dbd559f` |
| [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh) | `40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6` |
| [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) | `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` |
| [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e) | `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` |

The pinned policy admits Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). The Mathlib v4.37.1 checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` selects that same toolchain. The [manifest](../lean/lake-manifest.json) fixes Mathlib and its eight transitive packages. The checker revision file selects no replacement for this release.

## Checking the comparison

The [verification notes](verification.md) cover the complete declaration inventory and the mathematical boundaries. The full command below produces the machine-readable evidence for a specific checkout, including the Git commit, proof export hashes and independent checker receipts. Keep these reports outside the repository so that recording a digest does not change the snapshot being tested.

Negative controls can be reproduced on disposable copies. Change the last Challenge conclusion from `M ≠ ⊤` to `M = ⊤` and require a mismatch at `compare_statements`. Delete the final target from the configuration to test the ordered inventory check. Replace the final Solution proof with `sorry` to check rejection by both the fresh importer and the Comparator axiom check. Run the unmodified project separately. A dependency download or build failure does not establish any of these rejections.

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
3. `lake build Challenge` and `lake build Solution` run separately in `lean/`. Another fresh importer checks the Challenge declaration kinds, types, proof bodies, imports, `#check` results and `#print axioms`. Only the nine specified Challenge theorem bodies may use `sorry`. Challenge is absent from all proof imports and proof replays. `./scripts/package-hexagon.sh --check` checks the preserved paper files.
4. The Linux stage writes a temporary copy of the configuration, adding the bundled `con-ron` and `nanoda_bin` paths. It runs `lake comparator --config "$config" --json` in `lean/`. Read-only handles retain Lake's two temporary exports long enough to count actual theorem records, inspect axioms and hash the exact bytes after the process exits. Lake checks the types across the independent exports, then passes the same Solution export to all three kernels. Each step and kernel needs its own success record. The official outcome helpers also check the two external checker receipts.

The local command requires all three successes. The [pinned checker policy](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/kernel_outcomes.py) distinguishes an advisory NanoDa capacity issue from a rejection. Local ARM64 verification does not reproduce the registry's hosted hardware, remote provenance checks, resource controls, editorial review or acceptance decision.
