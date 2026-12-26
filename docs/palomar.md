# Palomar comparison and local verification

Jianuo Xu · *Every bilateral weighted shift has a nontrivial hyperinvariant subspace*

The comparison covers **nineteen statements**. The first two express the same Hilbert-space consequence in two coordinate systems. The [paper](../paper/main.tex), the full Lean development and the comparison have different scopes. The [coverage table](coverage.tsv) tracks the wider development.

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

## What the nineteen statements say

Each suffix below names one `BWSRegistry` theorem in both [Challenge](../lean/Challenge.lean) and [Solution](../lean/Solution.lean). The right column identifies the implementation theorem. For each hyperinvariance conclusion, **one** closed linear subspace over the indicated field, different from zero and the entire space, is quantified before **every** bounded linear operator in the commutant. Each such operator sends every vector of the subspace into that same subspace.

| Suffix | Source and scope | Implementation |
|---|---|---|
| `shields_question_23` | Sections 1 and 10, Theorem 3 on complex ℓ²(ℤ). A nonzero bounded shift satisfies `(Tx)(n+1) = a(n)x(n)` on every vector. Individual scalar weights may vanish. No positive lower bound or invertibility is assumed. | [`TI.shields_question_23`](../lean/TranslationInvariant.lean) |
| `hilbert_weighted_shift_hyperinvariant` | Theorem 3 with a ℤ-indexed orthonormal basis of any complex Hilbert space. The nonzero bounded operator shifts the basis by arbitrary complex weights. | [`TI.hilbert_weighted_shift_hyperinvariant`](../lean/Extensions.lean) |
| `exists_pair_exact` | Theorem 1, Sections 1 and 2. For every real φ on ℤ whose increments have absolute value at most L, two complex sequences satisfy f(0) = y(0) = 1. The bounds are K exp(φ(0) − φ(n))/(1+n²) and K exp(φ(n) − φ(0))/(1+n²), with K = √11 exp(8(L+2)). For every integer m the sum of f(n)y(n+m) converges absolutely to zero, with no conjugation. | [`TI.exists_pair_exact`](../lean/TranslationInvariant.lean) |
| `gbws_hyperinvariant` | Theorem 3. Assume unit vectors in a complex Banach space have dense linear span and uniformly bounded biorthogonal functionals. A nonzero bounded scalar shift on this system has a nontrivial closed hyperinvariant subspace. | [`TI.gbws_hyperinvariant`](../lean/Extensions.lean) |
| `finite_multiplicity_hyperinvariant` | Theorem 4, Section 4. For a finite-dimensional complex normed fibre V and 1 ≤ p ≤ ∞, assume a nonzero bounded T on ℓᵖ(ℤ,V) satisfies the operator-weight equation on every vector and coordinate. Then T has a nontrivial closed hyperinvariant subspace. This includes p = ∞, where finite support need not be dense. Linear maps on V are automatically continuous. | [`TI.finite_multiplicity_hyperinvariant`](../lean/Extensions.lean) |
| `lcg_left_action` | Theorem 5 in operator form. A nontrivial locally compact Hausdorff group has regular left Haar measure μ. A positive Borel weight w has upper and positive lower bounds on compact sets and a finite ratio bound for each left translation. For 1 ≤ p < ∞, bounded translations on Lᵖ(G,wᵖ dμ) act as F(s⁻¹x) almost everywhere, satisfy the norm bounds and group law, and map one nonzero proper closed subspace onto itself. | [`TI.lcg_left_action`](../lean/Extensions.lean) |
| `real_finite_multiplicity_hyperinvariant` | Remark 13. Theorem 4 for real normed fibres of finite dimension with no invertibility hypothesis. | [`TI.real_finite_multiplicity_hyperinvariant`](../lean/FibreResults.lean) |
| `finite_multiplicity_similarity` | Remark 13. Pointwise invertible weight products on a nonzero finite-dimensional real or complex fibre. The pairing condition at lag zero gives a uniform bound on condition numbers and an explicit bounded diagonal similarity. | [`TI.finite_multiplicity_similarity`](../lean/FibreResults.lean) |
| `finite_rank_hyperinvariant` | Remark 17. A real or complex Banach fibre of any dimension and a nonzero bounded finite-rank operator with uniformly bounded conjugates under the invertible products. The shift has a nontrivial closed hyperinvariant subspace. | [`TI.finite_rank_hyperinvariant`](../lean/FibreResults.lean) |

| `root_subsequence_chain` | Theorem 18, Section 8, simultaneous invariant family. For kⱼ → ∞, strong convergence of the positive Gram roots on one Hilbert fibre yields an increasing family invariant under all operators with the sampled power bound. Inclusion is strict across a spectral point. | [`TI.root_subsequence_chain`](../lean/RootChain.lean) |
| `root_subsequence_hyperinvariant` | Theorem 18, Section 8, hyperinvariance. A nonscalar root limit gives one nonzero proper closed subspace invariant under every commuting operator, even for singular weights and p = ∞. | [`TI.root_subsequence_hyperinvariant`](../lean/HamidPearcy.lean) |
| `log_subsequence_hyperinvariant` | Corollary 19, Section 8. Strong subsequential convergence of the normalized logarithms of the absolute products to a nonscalar self-adjoint operator suffices. Only the sampled products have to be invertible. | [`TI.log_subsequence_hyperinvariant`](../lean/HamidPearcy.lean) |
| `commuting_positive_hyperinvariant` | Corollary 20, Section 8. Commuting forward weights bounded below by a positive multiple of the identity converge strongly. Two distinct spectral points of their limit suffice. | [`TI.commuting_positive_hyperinvariant`](../lean/HamidPearcy.lean) |
| `hamid_pearcy_problem_4_4` | Corollary 21, Section 8, Problem 4.4. For the original Hamid–Pearcy matrix, both endpoints in the spectrum of the negative limit suffice. Neither a positive tail limit nor a point-spectrum restriction is needed. | [`TI.hamid_pearcy_problem_4_4`](../lean/HamidPearcy.lean) |
| `hamid_pearcy_chain` | Corollary 21, Section 8, strict chain. When the limiting spectrum contains [θ,1], the same left shift has a strictly increasing family of nontrivial closed hyperinvariant subspaces indexed by (θ,1). | [`TI.hamid_pearcy_chain`](../lean/HamidPearcy.lean) |
| `zero_free_noncyclic` | Theorem 23, Section 9, coefficients. For each σ in S⁺ one normalized zero-free series belongs to the weighted space. For every polynomial p the series of squared weighted errors for 1−pf converges to a value at least δ for the same δ > 0. | [`TI.zero_free_noncyclic`](../lean/HardyCorollary.lean) |
| `analytic_noncyclic` | Theorem 24, Section 9, bounded coordinate multiplication. Given a normalized zero-free u, a normalized zero-free f has proper closed polynomial span. The closure of all in-space bounded analytic multiples of f misses (1−2z)u. | [`TI.analytic_noncyclic`](../lean/AnalyticResult.lean) |
| `esterle_division` | Corollary 25, Section 9. On a nonzero Banach space of holomorphic functions with bounded forward and backward shifts and backward spectrum in the closed disc, a normalized zero-free f generates a proper closed invariant space admitting division. | [`TI.esterle_division`](../lean/Esterle.lean) |
| `esterle_hyperinvariant` | Theorem 27, Section 9. Under the same shift hypotheses, the closure of the in-space bounded analytic multiples of some normalized zero-free f is proper, hyperinvariant and admits division at every point of the disc. | [`TI.esterle_hyperinvariant`](../lean/EsterleCommutant.lean) |

For entries 7–9 the coordinate law holds on all vectors, including at p = ∞. Entries 8–9 use Wₙ₊₁ = Aₙ Wₙ and two-sided inverse families Rₙ. The initial product can be any invertible W₀, including I. The individual weights are then invertible. No uniform bound on their inverses is required.

For entries 10–13 the products start at the identity and use the forward half-axis. The spectral criterion uses positive roots of the Gram products on the fibre. Entries 14–15 are stated in the original leftward convention with both central identities. Reflection uses the negative tail. The point-spectrum restrictions can be omitted.

For entry 16 the coefficient product is finite convolution and the bounds refer to convergent sums. Both suprema in the hypotheses are finite by the adjacent ratio bounds. In entries 17–19 the bounded analytic factor only has to send the selected function into the space. The [larger development](verification.md) also gives a sharp Hilbert-space distance bound, an exact density criterion, simultaneous one-dimensional quotients and hyperinvariance of the polynomial span in the weighted Hardy model.

Corollary 6 is proved unconditionally by `TI.Hardy.corollary`. Its earlier proof and the deductions in Remarks 14 and 15 retain explicit external inputs. These deductions are outside the selection. See Section 10 of the paper and [the statement map](coverage.tsv).

## Versions, attribution and review

The [first release](https://github.com/x-jn/bilateral-weighted-shifts-lean/tree/d831ca40aeacc04fefe71bdad2f018b47415b20d) supplies six targets. [Version 2](https://github.com/x-jn/bilateral-weighted-shifts-lean/tree/58991889ca801cfbd3086b07294e67808af701be) adds three. Version 3 preserves all nine types, the 23 earlier TI modules and their 349 declaration rows. It adds ten targets. The nineteen Challenge statements import only Mathlib. Each Solution proof applies a theorem in the same development.

Codex agents checked the interfaces and proof applications against the mathematical questions. The [metadata](../lean/formalization.yaml) records the manuscript digest, prior work, automation and agent review. No human mathematical verification is claimed. Compare the complete revision and theorem list before relying on a registry record.

## Official full preflight

The [manual workflow](../.github/workflows/palomar-preflight.yml) calls the registry's reusable workflow for the exact public main commit at dispatch. Both pipeline references are pinned to the same full revision. It runs with `mode: full` and `execution_profile: palomar-standard-v1`, read-only repository contents and the project paths above. Its relationship field refers to the responsible author or maintainer. Review the selected commit and the mechanical report in [Actions](https://github.com/x-jn/bilateral-weighted-shifts-lean/actions/workflows/palomar-preflight.yml). A passing preflight is distinct from verification, editorial review and registration.

The [agent instructions](https://submit.palomar-registry.org/llms.txt) and the following public materials were checked for this revision on 26 December 2026.

| Material | Revision |
|---|---|
| [PalomarPolicy](https://github.com/PalomarRegistry/PalomarPolicy/blob/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f/CONTRIBUTING.md) | `248e2df9927bb3af9d2c7f6fa92f31b62dbd559f` |
| [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh) | `40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6` |
| [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) | `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` |
| [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e) | `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` |

The pinned policy admits Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). The Mathlib v4.37.1 checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` selects that same toolchain. The [manifest](../lean/lake-manifest.json) fixes Mathlib and its eight transitive packages. The checker revision file selects no replacement for this release.

## Checking the comparison

The [verification notes](verification.md) cover the complete declaration inventory and the mathematical boundaries. With a configured Linux guest, the full command below produces the machine-readable evidence for a specific checkout, including the Git commit, proof export hashes and independent checker receipts. Keep these reports outside the repository so that recording a digest does not change the snapshot being tested.

On trusted macOS checkouts, after building the locked project, `python3 -B scripts/macos_comparator.py --out /absolute/new/report.json` is another local diagnostic. It requires the exact Linux-namespace error from the default Comparator. It runs Lake with its own sandbox disabled inside a macOS `sandbox-exec` profile restricting writes to scratch and `.lake` and denying networking. It checks both exports and Lean's default kernel. It does not supply the Linux sandbox or the hosted second-kernel receipt.

## Reproduction

Run from a clean checkout on macOS. Build products under `lean/.lake` are ignored. Choose a new output directory outside Git. This command runs all stages after the one-time setup below.

```sh
export LEAN_NUM_THREADS=1
run_dir=$(mktemp -d)
./scripts/verify-palomar.sh --out "$run_dir/report"
git status --short
```

A successful full run writes `result.json` with `scope` equal to `full-local` and the exact commit and tree. It also writes `static.json`, `declarations.json` and `linux.json`. The last file contains the actual Lake JSON report, checker versions and binary digests, and both export receipts. The full command exits with an error if Lima is unavailable. Use `--static` for the source and metadata checks, or `--macos` for the host checks including the paper. These are explicitly partial runs. The Linux stage can be run separately in the guest as `./scripts/verify-palomar.sh --linux > ../linux.json` from a fresh Git archive with no `.lake`. It expects the pinned toolchain on `PATH`.

### Host tools

The previous release used Apple silicon running macOS 27.2.1. Install Git, Bash, elan, Lean 4.37.1, Python 3.11 or later, Ruby with Bundler 2.7.2 and Lima. Reference versions were Python 3.12.16, Ruby 3.4.5 and Lima 2.3.2. The paper check uses pdfLaTeX, `kpsewhich`, Poppler `pdfinfo` and `pdftotext`. See the [TeX environment](verification.md) for byte-for-byte PDF reproduction. The setup below uses a separate cache and the frozen PalomarSubmission Gemfile.lock, which pins Licensee 10.0.0.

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

Use an isolated, plain, unmounted Lima guest without SSH agent forwarding or imported user keys. The following setup uses the earlier Debian 13 ARM64 image and the official Lean release. On a machine with an existing matching guest, set the two `PALOMAR_` variables to its name and Lean bin directory. All package installation below takes place inside the disposable guest.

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
3. `lake build Challenge` and `lake build Solution` run separately in `lean/`. Another fresh importer checks the Challenge declaration kinds, types, proof bodies, imports, `#check` results and `#print axioms`. Only the nineteen specified Challenge theorem bodies may use `sorry`. Challenge is absent from all proof imports and proof replays. `./scripts/package-hexagon.sh --check` checks the preserved paper files.
4. The Linux stage writes a temporary copy of the configuration, adding the bundled `con-ron` and `nanoda_bin` paths. It runs `lake comparator --config "$config" --json` in `lean/`. Read-only handles retain Lake's two temporary exports long enough to count actual theorem records, inspect axioms and hash the exact bytes after the process exits. Lake checks the types across the independent exports, then passes the same Solution export to all three kernels. Each step and kernel needs its own success record. The official outcome helpers also check the two external checker receipts.

The local command requires all three successes. The [pinned checker policy](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/kernel_outcomes.py) distinguishes an advisory NanoDa capacity issue from a rejection. Local ARM64 verification does not reproduce the registry's hosted hardware, remote provenance checks, resource controls, editorial review or acceptance decision.
