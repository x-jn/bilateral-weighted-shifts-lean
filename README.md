# Every bilateral weighted shift has a nontrivial hyperinvariant subspace

**Jianuo Xu** · Version 3 · 26 December 2026

[Paper](paper/paper.pdf) · [TeX](paper/main.tex) · [Source ZIP](dist/bilateral-weighted-shifts-hexagon.zip) · [Hexagon record](https://hexagonmath.org/2612.07899) · [Proof guide](docs/verification.md) · [Literature](docs/literature.md)

Every nonzero bilateral shift with scalar weights on a complex Hilbert space has a closed subspace, different from zero and the whole space, invariant under **every** bounded operator commuting with the shift. Individual weights may vanish. This answers Shields’s Question 23. The proof constructs two normalized sequences whose bilinear cross-correlation vanishes at every integer lag.

## Two further questions

### Hamid–Pearcy Problem 4.4

For the [original operator matrix](https://acta.hu/download.phtml?id=2912#page=13), the answer is affirmative. With the given positivity, common lower bound and commutation, it suffices that both spectral endpoints belong to the spectrum of the negative strong limit. The full interval gives a strictly increasing family of nontrivial closed hyperinvariant subspaces, even when both limits coincide. [The Lean proof](lean/HamidPearcy.lean) retains both central identity blocks.

The underlying criterion works on $\ell^p(\mathbb Z,H)$ for any complex Hilbert fibre and $1\le p\le\infty$. Write $(Tx)(n+1)=A_nx(n)$, $W_0=I$ and $W_{n+1}=A_nW_n$ for $n\ge0$. A nonscalar strong subsequential limit of $(W_n^*W_n)^{1/(2n)}$ suffices. Products may be singular. [Theorem 18](lean/RootChain.lean) constructs a common invariant family even for all operators satisfying a uniform comparison of powers along the same subsequence. The [logarithmic criterion](lean/HamidPearcy.lean) requires invertibility only of the sampled products.

### A single zero-free generator

For each of the weights $\sigma\in S^+$ of [Esterle and Volberg](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=34), one $f\in H^2_\sigma$ satisfies $f(0)=1$, has no zeros in the disc and obeys

$$
\inf_{p\in\mathbb C[z]}\|1-pf\|_\sigma>0.
$$

Take a nearest normalized zero-free function to $1-2z$. Small variations by bounded analytic factors give the separation. Its [closed polynomial orbit](lean/HardyCommutant.lean) is proper, hyperinvariant, admits division and has index one. This gives an [unconditional proof of Corollary 6](lean/HardyCorollary.lean) independent of the earlier argument from Esterle–Volberg’s Theorem 5.8.

The [Banach space result](lean/AnalyticResult.lean) controls the distance to a prescribed target even for bounded analytic multiples that belong to the space. [Theorem 26](lean/HardyBoundary.lean) gives an exact density criterion for this stronger obstruction. Under Esterle’s shift hypotheses the [two closed spaces](lean/AnalyticIndex.lean) have one-dimensional quotients at every interior point. They need not be identified in the proof.

The paper distinguishes these arguments from qualitative deductions available from the work of Ji and Yang and of Atzmon, Godefroy and Kalton. The [literature notes](docs/literature.md) explain both deductions. No general conclusion is drawn for arbitrary infinite-dimensional operator weights.

## Formal statements

The [v2 snapshot](https://github.com/x-jn/bilateral-weighted-shifts-lean/tree/58991889ca801cfbd3086b07294e67808af701be) and [paper](https://hexagonmath.org/2612.07899v2) contain the first nine comparisons. The third revision retains all 23 earlier TI libraries and 349 declaration records, including real and complex finite multiplicity, diagonal similarity under transitivity, the finite-rank criterion on Banach fibres and the weighted translation results.

| Guide | Contents |
| --- | --- |
| [Statement map](docs/coverage.tsv) | Numbered results, hypotheses, precise scope and evidence |
| [Lean declarations](docs/declarations.tsv) | Types and axiom lists for 498 TI declarations |
| [Challenge](lean/Challenge.lean) and [Solution](lean/Solution.lean) | 19 independent specifications and their proofs, with [applications](checks/Acceptance.lean) |
| [Comparison guide](docs/palomar.md) | [Comparator configuration](lean/comparator.json), [metadata](lean/formalization.yaml) and reproduction instructions |

Only the isolated Challenge specifications contain proof holes. The proofs import no Challenge declarations. Section 10 and the [verification notes](docs/verification.md) describe the conditional arguments in Section 6 and Remarks 14–15 and identify the examples proved only on paper. A verification applies to the recorded commit and target list.

## Reproduce

Use Git, Bash, Python 3.11 or newer and elan. The package pins Lean 4.37.1 and Mathlib v4.37.1 at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. For a direct build and independent applications, start in the repository root.

```sh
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

The longer audit checks the 58 default proof modules, declaration types, dependencies, module replay and a closed export with 517 roots. The paper check needs pdfLaTeX, `kpsewhich`, `pdfinfo` and `pdftotext`. It compiles from the ZIP, whose only member is `main.tex`. The bibliography is embedded. Exact PDF bytes require the reference TeX environment.

```sh
./scripts/verify.sh
./scripts/package-hexagon.sh --check
```

See [local and hosted comparison](docs/palomar.md) for `./scripts/verify-palomar.sh`, which has additional prerequisites. The official full preflight is a separate [manually dispatched workflow](.github/workflows/palomar-preflight.yml).

The paper and development are primarily AI-generated. The [disclosure](lean/formalization.yaml) identifies the tools and agent reviews. No human mathematical verification is claimed.

## License and attribution

Jianuo Xu licenses all project-owned material in this repository under
[Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/),
SPDX identifier `CC-BY-4.0`. This covers the English paper, Lean formalization,
scripts, documentation and other original material. See [LICENSE](LICENSE)
for the full terms. Credit Jianuo Xu, link to the license and indicate changes.

Third-party works, dependencies and reused material retain their own attribution and terms.
