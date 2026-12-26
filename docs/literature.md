# Literature and scope of the third revision

The basic existence results in [Sections 8 and 9 of the paper](../paper/main.tex) can also be deduced from earlier arguments. Ji and Yang give a test that applies to the commuting shifts of Hamid and Pearcy. The proof of a theorem of Atzmon, Godefroy and Kalton supplies a way to find a zero-free noncyclic function. **No claim of priority is made.** The [Lean proofs](../lean/Solution.lean) proceed independently of these deductions and the example in Section 8.

## Operator weights and Hamid–Pearcy Problem 4.4

[Hamid and Pearcy (2006), Definitions 2.1–2.2, pp. 666–667](https://acta.hu/download.phtml?id=2912#page=4) use positive operators $P_j$ on a separable infinite-dimensional complex Hilbert space. Each spectrum lies in $[\theta,1]$, where $0<\theta<1$. Both strong limits $P_{\pm\infty}$ have spectrum $[\theta,1]$ and point spectrum contained in $(\theta,1)$. The restriction on eigenvalues concerns the limits. [Problem 4.4, p. 675](https://acta.hu/download.phtml?id=2912#page=13) adds pairwise commutation and asks for a nonzero proper closed subspace invariant under every bounded operator commuting with the shift.

The distinction from [Theorem 4.2, p. 672](https://acta.hu/download.phtml?id=2912#page=10) matters when the limits coincide. In that case the theorem requires a common nonzero proper reducing projection on whose range each weight acts as a scalar in $(\theta,1)$. Taking every weight to be multiplication by the coordinate on $L^2([\theta,1])$ with Lebesgue measure illustrates the remaining case. Problem 4.3 on p. 675 concerns invertible scalar shifts and is covered by [the second revision](https://hexagonmath.org/abs/2612.07899v2).

In formulas (2)–(4) of Hamid and Pearcy, the input at $j$ moves to $j-1$. Its weight is $P_j$ for $j<0$, the identity for $j=0,1$, and $P_{j-1}$ for $j\ge2$. Reflection therefore gives a right shift with forward weights $A_0=I$ and $A_n=P_{-n}$ for $n\ge1$. Write $W_n=A_{n-1}\cdots A_0$ for its ordered products and $R_n=(W_n^*W_n)^{1/(2n)}$. The commuting logarithms have strong Cesàro limit $\log P_{-\infty}$, so $R_n$ converges strongly to $P_{-\infty}$.

### A deduction from the fixed-vector test

[Ji and Yang, Proposition 3.4, pp. 11–12](https://arxiv.org/pdf/2608.21553v2#page=11) give a nontrivial closed hyperinvariant subspace on a separable complex Hilbert space when some fixed $x\ne0$ and unit $y$ satisfy

$$
\limsup_{n\to\infty}
\left(\langle y,|T^n|^{1/n}y\rangle-\|T^nx\|^{1/n}\right)>0.
$$

Here the block at coordinate zero of $|T^n|^{1/n}$ is $R_n$. Choose $\theta<u<a<b<1$ and unit vectors $v,w$ in the spectral subspaces of $P_{-\infty}$ for $[\theta,u]$ and $[b,1]$. Continuous cutoffs give $Q_nv\to v$ for $Q_n=\mathbf{1}_{[0,a]}(R_n)$. Choose a subsequence with $\sum_j\|(I-Q_{n_j})v\|<1/2$. Pairwise commutation lets us use all these projections at once. Their successive finite products applied to $v$ converge to a nonzero $v'$ fixed by each selected projection. Put $v'$ and $w$ at coordinate zero to obtain $x$ and $y$. Then $\|T^{n_j}x\|\le a^{n_j}\|v'\|$, while the quadratic forms converge to a value at least $b$. This supplies the required gap.

### What Section 8 adds

Consider any bounded operator-weighted right shift on $\ell^p(\mathbb Z,H)$, where $H$ is a complex Hilbert space and $1\le p\le\infty$. A strong subsequential limit $R$ of the positive roots on **one fibre** gives a common increasing family of closed subspaces. Every operator $C$ satisfying $\|T^{n_j}Cx\|\le K_C\|T^{n_j}x\|$ for all $j,x$ preserves each member. This includes all commuting operators, with $K_C=\|C\|$. Inclusion is strict across any open interval meeting the spectrum of $R$. A nonscalar limit suffices for a nontrivial hyperinvariant subspace, even for singular, noncommuting weights. The corresponding criterion for $n_j^{-1}\log|W_{n_j}|$ needs only the sampled products to be invertible. For Problem 4.4 the negative tail limit alone gives a strictly increasing family indexed by $(\theta,1)$. Having both endpoints in its spectrum already gives one nontrivial subspace.

Commutation and convergence of the two tails alone would be insufficient. In the first example of [Müller and Tomilov, §3 and Theorem 5.2](https://arxiv.org/pdf/2612.00340v1), the commuting positive weights tend to zero at both ends. There is no common positive lower bound. The forward roots have scalar limit zero and the shift has no nontrivial closed hyperinvariant subspace.

[Haagerup and Schultz, Definition 3.1, Lemma 3.2 and Theorem 8.1](https://www.numdam.org/item/10.1007/s10240-009-0018-7.pdf) use approximating vectors and prove a strong limit theorem in a finite factor. When every power is tested, the comparison algebra above is the Deddens algebra, studied for operator weights by [Petrovic and Sievewright, p. 577](https://www.acta.hu/download.phtml?id=3375). Only the first page of their article was available for inspection.

Section 8 gives an example where the finite-rank condition of Section 7 fails and the Ji–Yang test fails for the shift, its adjoint, its inverse and the adjoint of its inverse. In this example the algebra of operators with uniformly bounded conjugates by $W_j$ is scalar, so Case 1 of Section 4 still gives hyperinvariance.

## The single generator after Esterle–Volberg Problem 3

[Esterle and Volberg (2002), p. 191, (2.1)–(2.4)](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=7) use positive coefficient weights with adjacent ratios bounded above and away from zero. The two suprema $\sup_{p\ge0}\sigma(p+n)/\sigma(p)$ and $\sup_{p\ge0}\sigma(p)/\sigma(p+n)$ have $n$th roots tending to one. The squared norm is $\sum_{n\ge0}|\widehat f(n)|^2\sigma(n)^2$.

[Problem 3 and the paragraph following it, p. 218](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=34) distinguish a proper invariant subspace of index one without a common zero from such a space generated by one function. For $[f]=\overline{\mathbb C[z]f}$, continuous evaluations identify the common zeros with those of $f$. The second question asks for a zero-free $f$ with $[f]$ proper. One may normalize by $f(0)=1$. This conclusion makes no assertion about generators of a prescribed index-one subspace.

The earlier route through [Theorem 5.8, p. 214](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=30) and [Proposition 6.2, pp. 217–218](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=33) uses a bilateral representation. The Lean proof of that route keeps the representation as an explicit input. Section 9 proves the single-generator result independently.

### What the exponential-map argument yields

The proof of [Atzmon, Godefroy and Kalton (2004), Theorem 1, pp. 101–102](https://kaltonmemorial.missouri.edu/assets/docs/pos2004.pdf) contains a useful detail beyond the stated failure of transitivity. It selects a nonzero point **in the preserved closed set** and a nonzero real functional that annihilates the algebra orbit of that point. Their Remark 1(1) relates the theorem to [Atzmon and Godefroy (2001), Theorem 2](https://doi.org/10.1016/S0764-4442(00)01803-6).

For a separable Banach space of holomorphic functions with continuous evaluations and bounded coordinate multiplication $Z$, suppose a zero-free $u$ exists. Regard the space as real and take the real algebra of all complex polynomials in $Z$. Norm convergence implies uniform convergence on compact subdiscs by the uniform boundedness principle. Hurwitz's theorem therefore shows that the set consisting of zero and the zero-free functions is closed. It contains $u$ and excludes $(1-2z)u$. Every $\exp p(Z)$ preserves it by pointwise multiplication by $\exp p(z)$. The selected point thus has a polynomial orbit whose closure is a proper complex subspace, since the orbit is complex linear. Normalize the point at zero. In a nonseparable space every polynomial orbit already has separable closure.

### What Section 9 adds

In $E=H^2_\sigma$, every target $g$ with $g(0)=1$ and an interior zero has a nearest zero-free $f$ with $f(0)=1$. Write $D(f)=E\cap fH^\infty$. A bounded analytic factor need only send this particular $f$ into $E$. Since $[f]\subseteq\overline{D(f)}$, separating $g$ from this larger space proves noncyclicity. For every normalized $x\in\overline{D(f)}$ the proof gives $0<\|f-g\|\le\|x-g\|$.

The Banach space version assumes continuous point evaluations and at least one zero-free vector. It gives the same comparison with factor three. Among the functions with value one at zero, the relative boundary of the zero-free set is precisely the norm closure of its members with nondense $D(f)$.

In the weighted spaces, the normalized zero-free functions with nondense $D(f)$ are dense among all normalized zero-free functions exactly when $\sum_n\sigma(n)^{-2}=\infty$. Divergence therefore gives density of zero-free noncyclic functions. The equivalence concerns bounded analytic products. Only the forward density implication is asserted for polynomial orbits.

For $\sigma(n)=\exp(-\sqrt n)$, [Theorem 1 of El-Fallah, Kellay and Seip](https://doi.org/10.1017/S1474748012000035) implies that every bounded zero-free function is cyclic. Earlier examples for special weights appear in [Esterle and Volberg (2001), §5](https://www.theta.ro/jot/archive/2001-045-002/2001-045-002-003.pdf#page=29).

[Esterle's 2021 question, p. 173](https://www.mathnet.ru/eng/aa1775) asks for a proper nonzero invariant subspace with division at every interior zero. For nonzero spaces of [Definition 3.1](https://arxiv.org/pdf/2005.02695#page=8), Section 9 obtains $[f]\subseteq M=\overline{D(f)}\subsetneq E$. Both subspaces have division and index one, and $M$ is hyperinvariant. It suffices that $Z$ and the backward shift $B$, given by $Bf=(f-f(0))/z$, be bounded and that the spectral radius of $B$ be at most one. The argument needs no spectral radius bound on $Z$. In the weighted Hilbert spaces $[f]$ itself is hyperinvariant.

## Records checked and limits of the search

Checks on 25–26 December 2026 UTC covered journal texts, arXiv titles and full text, author names, spelling variants and related terms including Deddens algebras, weak invertibility and the division property. English searches were supplemented by French and Russian terminology for the analytic questions.

[Ji–Yang v2](https://arxiv.org/abs/2608.21553v2) is dated 8 September 2026. [Esterle's preprint](https://arxiv.org/abs/2005.02695) showed v1 of 6 May 2020. The review compared the 2021 paper with the preprint. The [2022 English edition](https://doi.org/10.1090/spmj/1724) was checked at the metadata level. [Kérchy and Pearcy](https://arxiv.org/abs/2503.13005v2) withdrew their separate preprint on 29 March 2025 after a counterexample to Theorem 3. This revision does not rely on the claimed shift corollary.

Searches of [Hexagon](https://hexagonmath.org/), [Zenodo](https://zenodo.org/) and [public GitHub repositories](https://github.com/x-jn/bilateral-weighted-shifts-lean) located no independent matching treatment of the stronger conclusions. [Crossref](https://api.crossref.org/works/10.1090/spmj/1724), [zbMATH](https://zbmath.org/5150161) and [OpenAlex](https://api.openalex.org/works?filter=cites%3AW2044638023) supplied bibliographic leads and citation checks. [OpenAlex's Hamid–Pearcy record](https://openalex.org/W7249301680) missed a known citation. GitHub repository metadata give only partial coverage of code and papers. The records checked showed no retraction flag for either original question paper. These observations cannot establish priority or rule out other deductions from earlier work.
