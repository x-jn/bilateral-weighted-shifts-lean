# Verification of the bilateral weighted shift results

**Every bilateral weighted shift has a nontrivial hyperinvariant subspace**

Jianuo Xu · 25 December 2026

This report covers the [paper](../paper/paper.pdf), [source archive](../dist/bilateral-weighted-shifts-hexagon.zip) and 14 proof modules in namespace `TI` in the initial commit of this repository. The proofs, paper, dependency lock and audit programs were verified together before publication. Later comparison statements are counted separately.

For every nonzero scalar bilateral weighted shift on a complex Hilbert space, the two Hilbert-space theorems give a **single nonzero proper closed subspace preserved by the full commutant**. Individual weights may vanish. Both the coordinate theorem and the Hilbert-basis theorem are unconditional. Corollary 6 and the conclusions in Remarks 14 and 15 have explicit external inputs, detailed below.

## Reproduction

Start from a clean checkout of the initial commit for the 14-module audit with Git, Bash, Python 3.9 or newer and elan. The paper checks also require pdfLaTeX, `kpsewhich`, `pdfinfo` and `pdftotext`. Run from the project root.

```sh
LEAN_NUM_THREADS=2 ./scripts/verify.sh
./scripts/package-hexagon.sh --check
./scripts/package-hexagon.sh
git diff --exit-code
```

The first command builds the project, checks each public statement and its axioms, replays all modules and verifies the closed proof export. Pass `--report` followed by a new filename to save the checked types and axioms as JSON. The second command checks the committed files without replacing them. The third rebuilds both files from [main.tex](../paper/main.tex). PDF byte comparison depends on the TeX installation, including fonts and package versions.

| Environment | Tested value |
| --- | --- |
| Platform | macOS 27.2.1, arm64 |
| Lean | `leanprover/lean4:v4.37.1`, release `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Lake | `5.0.0-src+6be762c` |
| Package | `BilateralWeightedShifts` |
| Mathlib | `v4.37.1`, `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Supporting tools | Git 2.54.0, Python 3.9.6, Poppler 26.11.0 |
| TeX | pdfTeX 3.141592653-2.6-1.40.29, TeX Live 2026, TinyTeX 2026.12.04 |

The reference macOS [TinyTeX release](https://github.com/rstudio/tinytex-releases/releases/tag/v2026.12.04) was the full Darwin archive. Its SHA-256 was `c6b2be2473875aca88d46377b02747ec894e74622179c47c5211841be5be6e73`.

## Clean build and checks

A clean macOS build used the nine locked public dependencies. The audit replayed all 14 modules. No previously compiled project modules were present.

### Statements and axioms

The [declaration table](declarations.tsv) records every reviewed name, module, exact printed type with whitespace normalized, and the complete list returned by `#print axioms`. The [statement map](coverage.tsv) links all 16 numbered items to these rows, including quantifiers and hypotheses. It contains 336 distinct declarations and eight additional entries for written derivations and outside results. The 26 rows in the paper's Section 8 table name 30 distinct declarations. All 30 were checked.

A fresh Lean process issued 336 `#check` and 336 `#print axioms` commands. The checker matched each response to the declaration and query it was expected to describe.

| Axioms | Count | Declarations |
| --- | --- | --- |
| None | 1 | `TI.tri` |
| `propext` | 1 | `TI.Scalar.diag_const` |
| `propext`, `Classical.choice`, `Quot.sound` | 334 | Every other row |

The 336 rows comprise 279 theorem declarations, 54 definitions or abbreviations and three structures. A separate enumeration of compiled module constants found 384 nonprivate, noninternal names. All 336 entries were present in their specified modules. The other 48 were structure machinery, instances, equation theorems and simplifier congruence lemmas. Full module replay covers private proofs and those extra names. The project proofs use no placeholders, custom axioms or native decision procedures. The audit also checks the permitted axiom set on the exported declarations.

### Kernel replay

The closed export of the 336 named roots and their dependencies has SHA-256 `af2b5cb8ce0b47df8b012e3ba3a76c20075e426bdb7201941a5f1ca8110df203`. The audit resolves declaration names in the export and rejects a missing root even if its name occurs as a reference. The default Lean kernel, `leanchecker-paranoid`, `lean4lean`, NanoDa, `con-leche` and `con-ron` each accepted that export on macOS. The `con-ron` count of 61,312 includes the dependency closure.

## Mathematical scope

The full statements are in [coverage.tsv](coverage.tsv). The following points explain the translations between the paper and the formal development.

- **Theorem 1 and Lemmas 7–8.** The one-step chord is at most $2\pi/N$ and the radial distance is at least $4/N$. The two adjacent ratios are at most $1+\pi/2<e$. Squaring therefore costs at most $e^2$. With $w=\exp\varphi$, $C=e^L$ and $R=e^2$, the identity $K^2=11(RC)^{16}$ gives $K=\sqrt{11}\exp(8(L+2))$. Conjugating the second output changes the Hermitian identity to the bilinear sum of the paper. `TI.exists_pair_exact` includes both values at zero, both pointwise estimates with $\varphi(0)$ and absolute convergence at every lag. The specialization $R=9$ still gives $\sqrt{11}(9C)^8$. The formal limit uses an ultrafilter. Lemma 8 expresses the logarithmic weights multiplicatively.
- **Corollary 2.** In the isometric model $x(n)=a(n)w(n)$, translation by $k$ sends $x(n)$ to $w(n)x(n-k)/w(n-k)$. The `Coordinates` module proves existence and uniqueness of representatives and the norm formulas. Separate actions on $\ell^p$ and $c_0$ give the identity, composition and equality of every translated subspace with the original one. The $\ell^p$ action also covers $p=\infty$.
- **Theorem 3 and the introduction.** Expanding `TI.HasNHS` and `TI.Scalar.HasNHS` gives one closed submodule distinct from bottom and top, then universal quantification over commuting continuous linear maps. The generalized theorem assumes a dense linear span, biorthogonality and a uniform bound on the dual family. No basis expansion or totality of this family is required. For invertible scalar shifts the strong closure statement uses pointwise norm approximation on finite sets of vectors. The formal proof uses Fourier uniqueness in a quotient. The text uses Fejér means.
- **Theorem 4.** `TI.finite_multiplicity_hyperinvariant` assumes the coordinate formula on every vector, including at infinity, and a finite-dimensional complex normed fibre. The matrix statement derived from single-coordinate tests by density requires finite $p$. The infinite-dimensional counterexamples are literature citations.
- **Theorem 5.** The setting is a nontrivial locally compact Hausdorff group with Borel structure and regular left Haar measure. The positive Borel weight has uniform upper and positive lower bounds on each compact set. For every $s$, the ratio $w(sx)/w(x)$ is bounded in $x$. The measure in `TI.WL` has density $w^p$ and the same null sets as Haar measure. For $1\le p<\infty$, `TI.lcg_left_translations` and `TI.lcg_left_action` construct bounded operators acting by $F(s^{-1}x)$ almost everywhere. The latter proves the norm bound, group law and equality of images for a common nontrivial closed subspace.
- **Remarks 9–13 and Proposition 11.** The higher decay estimate holds for each integer $k\ge1$. The proof controls tails by a moment estimate, which matters at $k=1$. A phase with square of frequency $1-d$ gives a real pair with the original constant. The orbit theorem takes the auxiliary weight $\lVert x_n\rVert$. Biorthogonality ensures positivity, and boundedness of the operator gives one of the two ratio bounds. Polynomial growth is treated using the higher decay estimate. The real results cover the orbit, generalized scalar shift, sequence spaces and group action.
- **Remark 16.** Two incomparable closed invariant subspaces are obtained for an invertible scalar shift at finite $p$. The paper's Hilbert-space observation for a putative unicellular shift also uses [Lü's unilateral theorem](https://doi.org/10.1007/BF02629939). The triangular reduction is a written argument.

The independent examples used a shift whose weight at zero is 1 and whose other weights are all zero. It sends the zeroth coordinate vector to the first, so it is nonzero. The coordinate Hilbert theorem at $p=2$ and the finite-fibre theorem at $p=\infty$ both applied. A third test used `TI.Hardy.sPlus_one` and `TI.Hardy.ev62` to realize the weight, translation and subspace hypotheses of `TI.Hardy.EVIntersection` simultaneously, without using that proposition. These checks concern realizability of the hypotheses.

### External mathematical inputs

1. **Corollary 6.** [Esterle and Volberg (2002)](https://www.numdam.org/item/ASENS_2002_4_35_2_185_0.pdf) use squared weights in (2.4) and (3.3) and bilateral invariance $SM=M$. The positive restriction includes index zero. Proposition 6.2 on pp. 217–218 supplies the extension. `TI.Hardy.ev62` proves it independently. The four conditions of Theorem 5.8 on p. 214 are divergence of the logarithmic series, eventual increase, eventual log-concavity and the growth bound. The proof uses $A=1$, $\alpha=2$ and an eventual upper bound $1/500<1/200$. The last assertion of Theorem 5.8 supplies a representation by nonpositive translates. `TI.Hardy.intersection_of_EV58` reduces this input to a nonzero vector supported on nonnegative indices. In `TI.Hardy.corollary_of_intersection` that intersection property is the sole external hypothesis. Closedness, properness, division, absence of common zeros and rank one of $N/zN$ follow in the coefficient model. The proof on p. 214 prints $s>1/4$. Corollary 5.7 on p. 213 supplies $0<s<1/4$, the range needed in Corollary 5.3 on p. 209. The footnote in Section 6 records this distinction.
2. **Remark 14.** [Limani, Theorem 5.12, p. 115](https://arxiv.org/pdf/2604.24900v1#page=115) is used for the measure with continuous density $Y$. The coefficient at $-n$ is $y(n)$. The continuous-density support assertion is the explicit hypothesis `TI.CartwrightLevinsonDensity`. The product identity, open gap, logarithmic normalization and deduction of $y=0$ are proved.
3. **Remark 15.** [Esterle and Volberg, Theorem 6.1, pp. 216–217](https://www.numdam.org/item/ASENS_2002_4_35_2_185_0.pdf#page=32) supplies nonexistence for the real-parameter family, expressed by `TI.Family.EV61`. The factor $1/2$ on the negative half-line accounts for squaring the weight. Parameter cofinality, equality of the two topologies, the Fréchet property, the translations and the deduction for integer parameters are proved. Each individual weighted space has a nontrivial invariant subspace.

These inputs are propositions passed as arguments to the indicated deductions. Their mathematical truth is outside the kernel checks. None is used to prove the Hilbert-space assertion.

## Bibliographic checks

- [Atzmon (2001), p. 1410](https://www.numdam.org/article/AIF_2001__51_5_1407_0.pdf#page=5) identifies Question 23 of Shields. The [survey record](https://doi.org/10.1090/surv/013/02) establishes the bibliographic details. The attribution of the question uses Atzmon's account. [Chevreau, Pearcy and Shields, p. 393](https://www.theta.ro/jot/archive/1981-006-002/1981-006-002-008.pdf#page=19) gives context for the noninvertible case and the commutant description.
- [Domar (1981), pp. 135–137](https://journals.msp.org/mscand/article/download/1747/1746#page=3) and [Domar (1997), Section 4](https://acadsci.fi/mathematica/Vol22/domar.pdf#page=9) were consulted directly. The [1983 chapter](https://doi.org/10.1007/BFb0064552) was available at the metadata level. Its mathematical context follows [Borichev, pp. 286–287](https://www.i2m.univ-amu.fr/perso/alexandre.boritchev/T107.pdf). Earlier sufficient conditions are attributed through [Atzmon (2005), p. 2050](https://ems.press/content/serial-article-files/46010#page=8).
- The claim attributed to [Hazarika and Das (2026)](https://doi.org/10.1007/s13226-026-00931-9) is restricted to the publisher's abstract about a proper diagonal component of the spectral radius algebra. The paper keeps the institutional attribution and actual titles for both infinite-multiplicity examples in references 20 and 21.
- Kérchy and Pearcy's [v1, Corollary 33](https://arxiv.org/pdf/2503.13005v1#page=24) is identified separately from the [v2 withdrawal notice](https://arxiv.org/abs/2503.13005v2) concerning a counterexample to their Theorem 3. No result here depends on the withdrawn argument. The bibliography checks establish the stated attributions, without a claim of publication priority.

## Source and PDF checks

The [Hexagon source requirements](https://hexagonmath.org/about) were checked on 25 December 2026. The archive contains a single unencrypted regular file, `main.tex`, at its root. The member has no extra fields, path components or links. Its CRC and bytes were verified. Archive plus extracted file total **100,568 bytes**, within both the 100 MiB archive and 250 MiB combined limits.

| Tested file | Bytes | SHA-256 |
| --- | ---: | --- |
| `paper/main.tex` | 50,227 | `757574f2721482a1e11cbe636912e28e6706fa18fe654ce3e5518047085acbd8` |
| `dist/bilateral-weighted-shifts-hexagon.zip` | 50,341 | `dd11786073d76fc25f6f36f4cf6c86136da47dfd3becebf2dc75b5a7761b5eff` |
| `paper/paper.pdf` | 448,235 | `43c4f8d74d7fd066dcb6a5ab1e3d5916130eaad99bfa762ffae1d61253a32a74` |

Two script runs checked the committed and regenerated archives. An additional extraction into a new directory outside the repository began with only `main.tex`. The independent offline command was run three times with network access denied and shell escape disabled.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error main.tex
```

All three passes exited 0. The script also enables `-recorder` and checks inputs against the TeX installation and the extracted source and its own auxiliary files. It sets `TZ=UTC`, `SOURCE_DATE_EPOCH=1798156800` and `FORCE_SOURCE_DATE=1`. Both auxiliary files stabilized on passes 2 and 3. The last log had no undefined references, missing glyphs, box warnings or other TeX diagnostics. The separately compiled PDF matched the tracked copy byte for byte.

`pdfinfo` confirmed the exact title and sole author. `pdftotext` confirmed the visible byline and section text, and bounding boxes were within the page margins. The 16 numbered statements, 38 labels, 22 cited bibliography entries and all page numbers were checked. All 26 fonts are embedded. Each of the 12 pages was rendered at 116 dpi and viewed, including the title, mathematical displays, Section 8 table and bibliography. The final renderings matched the inspected pages byte for byte.
