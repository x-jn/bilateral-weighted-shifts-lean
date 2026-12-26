# Verification of the bilateral weighted shift results

**Every bilateral weighted shift has a nontrivial hyperinvariant subspace**

Jianuo Xu · Version 3 · 26 December 2026

[Paper](../paper/paper.pdf) · [TeX source](../paper/main.tex) · [Source archive](../dist/bilateral-weighted-shifts-hexagon.zip) · [Statement map](coverage.tsv) · [Lean declarations](declarations.tsv) · [Comparison targets](../lean/comparator.json)

The two main additions are the solution of Hamid–Pearcy Problem 4.4 and the single-generator result following Esterle–Volberg Problem 3. **Corollary 6 now has an unconditional proof** in `TI.Hardy.corollary`. The paper also retains the earlier conditional proof. The [original release](https://github.com/x-jn/bilateral-weighted-shifts-lean/tree/v1.0.0) and the [version 2 source](https://github.com/x-jn/bilateral-weighted-shifts-lean/tree/58991889ca801cfbd3086b07294e67808af701be) identify the earlier scopes.

## Evidence for this revision

| Check | Recorded result |
| --- | --- |
| Default Lean build | Passed. The [Lake configuration](../lean/lakefile.toml) lists 57 TI libraries and `Solution` as the 58 default targets. `Challenge` is separate. |
| [Independent applications](../checks/Acceptance.lean) | Passed with warnings treated as errors. The file contains 13 applications and 44 `#print axioms` commands, including all 19 `BWSRegistry` theorems. |
| Declaration audit | Passed for 498 TI declarations. The first 349 rows match version 2 byte for byte. The other 149 are additions. |
| Solution interfaces | A fresh importer checked all 19 elaborated `Solution` types against their TI counterparts by kernel definitional equality. |
| Axiom dependencies | All 498 TI declarations and all 19 Solution theorems use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The table includes definitions as well as proof statements. |
| Manuscript and archive | The archive source matched the manuscript byte for byte. Recompilation reproduced the PDF. The file inventory is below. |

The [specification](../lean/Challenge.lean) imports Mathlib. Its proof placeholders are confined to the specification. The [implementations](../lean/Solution.lean) import the proved modules. The [acceptance file](../checks/Acceptance.lean) imports the proof modules. Its applications include the supremum-norm endpoint, unitary transport, the unweighted Hardy space and the action of an arbitrary commuting operator on a singly generated space.

**Scope of the local checks.** The type check above compares `Solution` with TI. A separate Comparator run compares `Challenge` with `Solution`. On macOS, the default `lake check --paranoid` and `lake comparator` commands each exited with code 2 because their `bwrap` sandbox requires Linux namespaces. An earlier comparison covered 18 statements. It does not certify the current 19-statement configuration. Module replay, independent export checks, registry preflight and remote verification each require a separate report tied to the exact revision and target list.

## Reproduction

Start at the root of a clean checkout. Use Git, Bash, Python 3.11 or newer, elan and the pinned [Lean toolchain](../lean/lean-toolchain) and [dependency manifest](../lean/lake-manifest.json). The package is `BilateralWeightedShifts`, with Lean `v4.37.1` and Mathlib `v4.37.1` at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The paper check requires pdfLaTeX, `kpsewhich`, `pdfinfo` and `pdftotext`.

The following commands run the build and independent applications.

```sh
git rev-parse HEAD
(
  set -e
  cd lean
  export LEAN_NUM_THREADS=1
  lake --no-build build +Mathlib:olean || lake exe cache get
  lake --no-build build +Mathlib:olean
  lake build
  lake env lean -DwarningAsError=true ../checks/Acceptance.lean
)
```

The [audit script](../scripts/audit.py) includes the build and applications. It also checks dependency pins, declaration types and axiom lists, then requests module replay and a closed export for 517 roots. The following commands run that suite and check the committed paper artifacts.

```sh
LEAN_NUM_THREADS=1 ./scripts/verify.sh
./scripts/package-hexagon.sh --check
git diff --exit-code
```

Pass `--report` and a new filename to `verify.sh` to retain the checked types and axiom lists as JSON. The [replay script](../scripts/replay.py) uses the toolchain checkers under `sandbox-exec` on macOS and Lake's sandboxed export check on Linux. See the [comparison guide](palomar.md) for the separate platform requirements and snapshot checks performed by `scripts/verify-palomar.sh`. A static check alone covers the snapshot and metadata. Record the checkout, target count, commands and exit codes with any comparison report.

## Statement guide

The [coverage table](coverage.tsv) gives the hypotheses and conclusions for individual declarations. The [declaration table](declarations.tsv) gives the checked types. The 19 entries in [comparator.json](../lean/comparator.json) are a selection from this larger development.

| Entries | Mathematical content |
| --- | --- |
| 1–9 | The nine earlier comparisons, including both Hilbert-space formulations, the quantitative sequence theorem, generalized scalar shifts, finite multiplicity over both fields, left translations, diagonal similarity and the finite-rank criterion. |
| 10–13 | A simultaneous invariant family from product roots, its nonscalar consequence, the logarithmic criterion and commuting positive forward weights. |
| 14–15 | The original Hamid–Pearcy matrix with the endpoint hypothesis for existence and the interval hypothesis for a strictly increasing family. |
| 16–19 | A nonvanishing power series with a uniform polynomial gap, the Banach-space separation result, division in a singly generated space and hyperinvariance of the closed space of bounded analytic products. |

### Bilateral shifts and translations

For every nonzero scalar bilateral weighted shift on a complex Hilbert space, one nonzero proper closed subspace is preserved by **every** commuting bounded operator. Individual scalar weights may vanish. The coordinate convention is $(Tx)(n+1)=A_nx(n)$. At $p=\infty$ the formula is required on every vector. Tests on vectors supported at a single coordinate alone do not give the needed density argument there.

- `TI.exists_pair_exact` gives $f(0)=y(0)=1$, the estimates with $K=\sqrt{11}\exp(8(L+2))$ and absolute convergence of $\sum_n f(n)y(n+m)=0$ at every integer lag. The sum is bilinear. The Hilbert inner product used elsewhere is linear in the second variable.
- For the scalar invertible shift on complex $\ell^p$ with $1\le p<\infty$, `TI.shift_onto_iff_hyperinvariant` identifies $TM=M$ with hyperinvariance for closed $M$. Invertibility always implies that a hyperinvariant subspace is mapped onto itself. `TI.onto_not_hyperinvariant` shows why the converse fails in multiplicity two.
- The weighted coordinate change $x(n)=a(n)w(n)$ gives translation by $k$ as $w(n)x(n-k)/w(n-k)$. The sequence-space results cover weighted $c_0$ and $\ell^p$, including $\ell^\infty$. The locally compact group result uses regular left Haar measure, density $w^p$ and $1\le p<\infty$. The operators act by $F(s^{-1}x)$ almost everywhere and carry a common closed subspace onto itself.
- The real and complex finite-dimensional results include the singular-weight case. The diagonal similarity uses the pairing condition at lag zero in the transitive case. The sufficient condition for arbitrary Banach fibres is a nonzero finite-rank operator in the specified diagonal algebra. The [Müller–Tomilov example](https://arxiv.org/pdf/2612.00340#page=9) and the deduction concerning its diagonal algebra are literature-based arguments.

### Growth on a Hilbert fibre

For a complex Hilbert fibre and $1\le p\le\infty$, set $W_0=I$, $W_{n+1}=A_nW_n$ and $R_n=(W_n^*W_n)^{1/(2n)}$ for positive $n$. [`TI.root_subsequence_chain`](../lean/RootChain.lean) uses strong convergence $R_{k_j}\to R$ on this fibre for $k_j\to\infty$. The products may be singular. Its increasing closed spaces are simultaneously invariant under all bounded $C$ satisfying

$$
\|T^{k_j}Cx\|\le K_C\|T^{k_j}x\| \qquad\text{for all }j,x .
$$

The inclusion $M_s\subsetneq M_t$ is strict when a spectral point of $R$ lies strictly between $s$ and $t$. A nonscalar limit gives a nontrivial hyperinvariant subspace. The [logarithmic result](../lean/HamidPearcy.lean) requires invertibility only at the sampled products. The commuting positive version uses the forward weights, a common positive lower bound and strong convergence to a nonscalar limit. The formal proof works with continuous functional calculus of the Gram operators.

[Hamid and Pearcy](https://acta.hu/download.phtml?id=2912) use a left shift. Input $j$ moves to $j-1$ with weight $D_j$ equal to $P_j$ for $j<0$, $I$ for $j=0,1$ and $P_{j-1}$ for $j\ge2$. Reflection gives the right-shift weights $A_n=D_{-n}$. The limit governing the proof is $P_{-\infty}$. Under the original weight bounds and commutation, the two spectral endpoints suffice for `TI.hamid_pearcy_problem_4_4`. The full interval gives `TI.hamid_pearcy_chain`, strictly increasing on $(\theta,1)$. [Unitary transport](../lean/ShiftEquivalence.lean) and a [rational diagonal example](../lean/HPExample.lean) cover the change of representation and a concrete case of equal limits. The proof requires neither different limits nor a common scalar block. The point-spectrum restrictions in the original question concern the limits and are unnecessary for this implication.

### A single zero-free generator

[Esterle and Volberg, p. 218](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=34) distinguish an index-one space with no common zero from the stronger existence of one zero-free generator. For every $\sigma\in S^+$, the Lean model uses the nonnegative part of $\ell^2(\mathbb Z)$, with $x_n=\sigma(n)\widehat f(n)$. Both ratio suprema are finite by iteration of the adjacent bounds.

[`TI.zero_free_noncyclic`](../lean/HardyCorollary.lean) gives a single series with $f(0)=1$, finite weighted square sum and a nonzero sum at every interior point. One $\delta>0$ satisfies $\|1-pf\|_\sigma^2\ge\delta$ for every complex polynomial $p$. The error series is proved convergent for each $p$. The minimum argument uses a weak ultrafilter limit, convergence at moving points and the minimum modulus principle. The theorem `TI.Hardy.single_generator` gives the same function for the nonvanishing assertions, division in its closed polynomial orbit and index one. For a nearest normalized zero-free $f$ to a normalized target $g$ with a zero, the [separating functional](../lean/HardyCertificate.lean) uses $h=f-g$ and $\Lambda(x)=\langle h,x\rangle-x(0)\langle h,f\rangle$.

Write $D(f)=E\cap fH^\infty(\mathbb D)$ and $[f]=\overline{\mathbb C[z]f}$. The factor in $D(f)$ need only send this particular $f$ into $E$.

- [`TI.analytic_separation`](../lean/AnalyticResult.lean) works in a complex Banach space of analytic functions with continuous point evaluations and a normalized zero-free seed $u$. For a prescribed normalized target $g$ having an interior zero, it gives a normalized zero-free $f$ with $0<\|f-g\|\le3\|x-g\|$ for every normalized $x\in\overline{D(f)}$. If multiplication by $z$ is bounded, $g=(1-2z)u$ gives a proper polynomial orbit for the resulting $f$.
- [`TI.analytic_boundary_iff`](../lean/AnalyticBoundary.lean) identifies the closure of the normalized zero-free functions with nondense $D(f)$ with the boundary of the normalized zero-free set relative to $x(0)=1$. For the weighted Hardy space, [`TI.Hardy.dominated_density_iff`](../lean/HardyBoundary.lean) gives density among normalized zero-free functions exactly when $\sum_n\sigma(n)^{-2}=\infty$. Divergence also implies density of polynomially noncyclic functions. The equivalence concerns $D(f)$.
- For the nonzero Banach spaces of analytic functions in [Esterle's question](https://arxiv.org/abs/2005.02695), the forward and backward shifts are bounded and only the backward spectrum needs to lie in the closed disc. The proof derives continuity of the initially algebraic evaluations. [`TI.esterle_two_spaces`](../lean/AnalyticIndex.lean) gives the same $f$ for $0\ne N=[f]\subseteq M=\overline{D(f)}\subsetneq E$. The space $M$ is hyperinvariant. The inclusion allows equality. Both spaces admit division. For every $|a|<1$, evaluation identifies both $N/(Z-aI)N$ and $M/(Z-aI)M$ with $\mathbb C$.
- In [the weighted Hardy case](../lean/HardyCommutant.lean) the commutant is the strong operator closure of polynomials in $Z$. Every closed invariant space is hyperinvariant, including $[f]$ itself.

## External inputs and written arguments

The following propositions occur as arguments of specific conditional deductions. The axiom audit of those deductions does not prove the propositions themselves.

- **The first proof of Corollary 6** uses [Esterle–Volberg, Theorem 5.8](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=30). `TI.Hardy.ev62` proves the required extension. `TI.Hardy.corollary_of_EV58` takes the representation hypothesis and `TI.Hardy.corollary_of_intersection` takes its weaker intersection consequence. The independent single-generator proof gives `TI.Hardy.corollary` for every $\sigma\in S^+$ with neither hypothesis.
- **The decay limit** in Remark 14 uses `TI.CartwrightLevinsonDensity` for the continuous-density support theorem. The [source for that input](https://arxiv.org/pdf/2604.24900v1#page=115) and the proved Fourier reduction are distinguished in the statement map.
- **The countable family** in Remark 15 uses `TI.Family.EV61` for the real-parameter nonexistence assertion of [Esterle–Volberg, Theorem 6.1](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=32). The cofinality, topology comparison and deduction for integer parameters are formalized.

The deductions from [Ji and Yang](https://arxiv.org/abs/2608.21553v2) and [Atzmon, Godefroy and Kalton](https://doi.org/10.1023/B:POST.0000042837.92132.73), the moving-direction example and the [bounded-generator comparison](https://doi.org/10.1017/S1474748012000035) are arguments in the paper. The independent Lean proofs do not take these results as hypotheses. The [literature notes](literature.md) provide additional context.

## Sources for the earlier results

- [Atzmon (2001), p. 1410](https://www.numdam.org/article/AIF_2001__51_5_1407_0.pdf#page=5) identifies Question 23 of Shields. The [survey record](https://doi.org/10.1090/surv/013/02) establishes the bibliographic details. The attribution of the question uses Atzmon's account. [Chevreau, Pearcy and Shields, p. 393](https://www.theta.ro/jot/archive/1981-006-002/1981-006-002-008.pdf#page=19) gives context for the noninvertible case and the commutant description.
- [Domar (1981), pp. 135–137](https://journals.msp.org/mscand/article/download/1747/1746#page=3) and [Domar (1997), Section 4](https://acadsci.fi/mathematica/Vol22/domar.pdf#page=9) were consulted directly. The [1983 chapter](https://doi.org/10.1007/BFb0064552) was available at the metadata level. Its mathematical context follows [Borichev, pp. 286–287](https://www.i2m.univ-amu.fr/perso/alexandre.boritchev/T107.pdf). Earlier sufficient conditions are attributed through [Atzmon (2005), p. 2050](https://ems.press/content/serial-article-files/46010#page=8).
- The claim attributed to [Hazarika and Das (2026)](https://doi.org/10.1007/s13226-026-00931-9) is restricted to the publisher's abstract about a proper diagonal component of the spectral radius algebra.
- Kérchy and Pearcy's [v1, Corollary 33](https://arxiv.org/pdf/2503.13005v1#page=24) is identified separately from the [v2 withdrawal notice](https://arxiv.org/abs/2503.13005v2) concerning a counterexample to their Theorem 3. The withdrawn argument is not used here.
- [Borichev, pp. 179–181](https://www.i2m.univ-amu.fr/perso/alexandre.boritchev/T105.pdf#page=3) distinguishes strict one-sided invariance from equality for the spaces he treats. The growth restriction reported there is incompatible with bounded adjacent weight ratios. The discussion of the 1983 result relies on that account.
- [Atzmon, pp. 32–34](https://jot.theta.ro/jot/archive/1984-011-001/1984-011-001-001.pdf#page=30) identifies the relationship to Gellar and Herrero. [Hamrouni and Hofmann, Section 2.1](https://arxiv.org/pdf/1604.05885#page=2) identify the cited proposition for Weil’s lemma.
- [Atzmon’s note added in proof](https://www.numdam.org/item/10.5802/aif.1859.pdf#page=13) reports an extension to nonreflexive spaces. [Lomonosov and Shulman, pp. 61 and 68](https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&option_lang=eng&paperid=9793&what=fullteng) state Corollary 3.13 and give its proof. The symmetry observation concerns the real subspace used in that argument. It does not assert that the conclusion fails.
- The [unilateral result of Lü](https://doi.org/10.1007/BF02629939) enters the written triangular reduction in the discussion of unicellular shifts.

## Paper checks and version identifiers

[The packaging command](../scripts/package-hexagon.sh) with `--check` compares the archived source with `paper/main.tex` and compiles in a fresh directory with shell escape disabled. The archive contains one unencrypted member, `main.tex`. With pdfTeX 3.141592653-2.6-1.40.29 (TeX Live 2026), cross-references stabilized after three runs with no layout or font diagnostics. The check counted **24 pages, 27 numbered results, 64 labels and 39 references**. PDF bytes depend on the TeX distribution, packages and fonts. Running the command without `--check` regenerates the archive and PDF.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `paper/main.tex` | 106,001 | `28918e7b4dfe1097e47c1633152fbe3e36294b3423541ca97394939a30abe6ff` |
| `dist/bilateral-weighted-shifts-hexagon.zip` | 106,115 | `70f2668d73fbb11f0c04c6493b281c5ab13810d9bb236fefbc1915d152ad442c` |
| `paper/paper.pdf` | 534,469 | `81b38fc4b08ecf2925d13558150d73ebbdc325fec26b1f21f3c2972a22e3526e` |

The SHA-256 of the audited `docs/declarations.tsv` is `53cea33ee98fd839ccf83fd710de0ad24ffd2a5010ffc6f403d305511dca9faa`. These identifiers describe local artifacts and make no claim of publication or registration. The manuscript reports AI assistance. No independent human verification is claimed.
