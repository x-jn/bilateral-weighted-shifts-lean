# Every bilateral weighted shift has a nontrivial hyperinvariant subspace

**Jianuo Xu** · 25 December 2026

[Paper (PDF)](paper/paper.pdf) · [Single-file pdfLaTeX source](paper/main.tex) · [Source ZIP](dist/bilateral-weighted-shifts-hexagon.zip)

Every nonzero bilateral shift with scalar weights on a complex Hilbert space has a closed subspace, different from zero and the whole space, that is invariant under **every** bounded operator commuting with the shift. Individual weights may vanish. This answers Shields’s Question 23.

The proof constructs two normalized sequences whose bilinear cross-correlation vanishes at every integer lag. Theorem 1 gives the explicit constant $\sqrt{11}\exp(8(L+2))$. Applications include weighted sequence spaces, generalized shifts on Banach spaces, finite-dimensional operator weights for $1\le p\le\infty$, and left translations on locally compact groups.

## Formal statements

The coordinate and Hilbert-basis formulations are [`TI.shields_question_23`](lean/TranslationInvariant.lean) and [`TI.hilbert_weighted_shift_hyperinvariant`](lean/Extensions.lean). Section 8 and the [statement map](docs/coverage.tsv) distinguish direct proofs, equivalent models and conditional deductions. The [declaration table](docs/declarations.tsv) records each checked type and its axioms. See the [verification report](docs/verification.md) for the scope of the proof audit and reproduction details.

The Hardy-space application uses a consequence of Esterle–Volberg, Theorem 5.8. The weight extension, division property and index computation are proved in Lean. Remarks 14 and 15 use the Cartwright–Levinson theorem and Esterle–Volberg, Theorem 6.1, respectively.

## Reproduce

Use Git, Bash, Python 3.9 or newer and elan. The `BilateralWeightedShifts` package pins Lean 4.37.1 and Mathlib v4.37.1 at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From this directory run

```sh
./scripts/verify.sh
```

This retrieves the Mathlib cache, builds all targets, runs a fresh importer with `#check` and `#print axioms`, compares the results with the declaration table, replays the modules and checks the exported proofs. Use `LEAN_NUM_THREADS=2` to limit Lean parallelism.

With pdfLaTeX, `kpsewhich` and Poppler’s `pdfinfo` and `pdftotext` on the search path, run

```sh
./scripts/package-hexagon.sh --check
./scripts/package-hexagon.sh
```

The first command checks the committed ZIP and PDF byte for byte with the reference TeX installation. The second rebuilds both from `paper/main.tex`, compiling the extracted ZIP in an empty temporary directory. The archive contains only `main.tex`. The bibliography is embedded.

## License and attribution

Jianuo Xu licenses all project-owned material in this repository under
[Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/),
SPDX identifier `CC-BY-4.0`. This covers the English paper, Lean formalization,
scripts, documentation and other original material. See [LICENSE](LICENSE)
for the full terms. Credit Jianuo Xu, link to the license and indicate changes.

Third-party works, dependencies and reused material retain their own attribution and terms.
