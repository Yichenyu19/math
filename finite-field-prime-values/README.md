# Bateman–Horn over fixed finite fields

[English](README.md)　/　[简体中文](README.zh.md)

[English](README.md)　/　[简体中文](README.zh.md)

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)

School of Mathematics, China University of Mining and Technology, Xuzhou, China

[Quadratic preprint](paper/inseparable-quadratics.pdf) · [TeX](paper/inseparable-quadratics.tex) · [Lean entry point](formalization/VerifyBH.lean) · [Verification](verification/characteristic-two.md) · [Bibliography](../CITATION.bib) · [All projects](../README.md)

Here a prime value means an irreducible polynomial. The field stays fixed while the degree of the input grows. There are two positive results with different quantifiers and a separate research draft on general tuples.

## One inseparable quadratic in characteristic two

Let $K=\mathbb F_q$ have characteristic two, including $q=2$. Fix $A,B\in K[T]$ with $A\ne0$, $\gcd(A,B)=1$ and $B/A$ a nonsquare in $K(T)$. Fix $\gamma\in K^\times$. Among the $q^n$ polynomials $F$ of degree $n$ with leading coefficient $\gamma$, let $N(n)$ count those for which $AF^2+B$ is irreducible. Put

$$
M(n)=\frac{q^n}{2n+\deg A}
\prod_{P\mid A}\left(1-q^{-\deg P}\right)^{-1},
$$

where the product runs over distinct monic irreducible divisors. For some $C>0$ depending on the fixed data and all $n\ge 2$,

$$
|N(n)-M(n)|\le C M(n)\frac{(\log n)^3}{n^{1/3}}.
$$

Thus every sufficiently large degree supplies an input. For $A=1$ and $B=T$ the main term is $q^n/(2n)$. See Theorems 1.1 and 10.1 of the [preprint](paper/inseparable-quadratics.pdf).

| Inspect | Lean source |
| --- | --- |
| Degree and leading coefficient | [Folding.lean](formalization/BHQ4/Folding.lean) · `mem_polyBox` |
| Counting function and product | [GeneralInnerClosure.lean](formalization/BHQ4/GeneralInnerClosure.lean) · `countIrredGeneralQuad`, `bhSingularFactor` |
| Character sum estimate | [WeilKloosterman.lean](formalization/BHQ4/WeilKloosterman.lean) · `weilKloostermanAll_holds` |
| $F^2+T$ and its binary-field specialization | [Unconditional.lean](formalization/BHQ4/Unconditional.lean) |
| General estimate and eventual existence | [GeneralUnconditional.lean](formalization/BHQ4/GeneralUnconditional.lean) · `q4_general_asymptotic_unconditional_ratFunc` and `q4_general_exists_irreducible_eventually_unconditional` |

The intermediate [counting argument](formalization/BHQ4/MainTheorem.lean) accepts a Weil–Kloosterman estimate as input. The final statements use a proof of that estimate. The polynomial version uses the equivalent condition that $AB$ is not a square.

## Two fixed quadratics over the binary field

A separate [Lean development](formalization/BHFF/HQF2ZeroWeilPairs.lean) studies the following pair for the **same** input $B\in\mathbb F_2[T]$.

$$
\begin{aligned}
\Gamma_0(B)&=1+(T+1)B+T(T+1)^2 B^2,\\
\Gamma_1(B)&=1+TB+T^2(T+1)B^2.
\end{aligned}
$$

For every odd integer $a\ge3$, at least $\varphi(2^a-1)/(2a)$ monic inputs of degree **$2^{a-1}-2$** make both outputs irreducible. The existence theorem gives distinct outputs of degree $2^a-1$. For instance $a=3$ gives input degree 2 and output degree 7. The set of successful inputs is infinite. The estimate is a lower bound on this sequence of degrees. It gives no all-degree asymptotic.

This result is supplied as source and [theorem statements](formalization/VerifyBH.lean), separate from the single-quadratic preprint. For this result cite the software and the declaration `BHFF.HQF2ZeroWeil.hq_f2_zero_weil_infinite_simultaneous_irred`.

## General tuples remain open

[Research draft](paper/CP20-paper.pdf) · [TeX](paper/CP20-paper.tex) · [Scope and gaps](paper/STATUS.md) · [中文导读](docs/README.zh.md) · [证明义务](docs/证明义务.zh.md)

The draft studies simultaneous irreducibility for several specializations in $K[T]$ and characteristic-two parity obstructions invisible on proper subtuples. The [short CI entry point](formalization/CP20.lean) checks four auxiliary statements. Its three-form exclusion assumes a sign identity. The larger [development](formalization/CP20/) includes results on the quadratic family and equation (7). Neither the short check nor the two results above closes the general asymptotic. Open steps include periodicity, classwise constancy, geometric and cohomological inputs, descent, middle-range estimates and the final joint moment.

## Reproduce and cite

See [reproduction commands](verification/reproducibility.md) for separate targets, [software metadata](CITATION.cff) and [BibTeX](../CITATION.bib). Use `Wang2026Inseparable` for the preprint and `Wang2026FiniteFields` for the broader draft. For Lean, record the exact Git commit, module and declaration. AI tools including Claude Code and OpenAI Codex assisted in the research, formalization and editing. No journal publication, external peer review or priority is claimed. Licensing of original material is pending.

中文摘要　特征二单个不可分二次式有带误差的计数渐近。二元域上一对特定二次式有无穷多个同时不可约输入。一般多项式组的渐近定理和整数 Bateman–Horn 猜想仍未由这些结果解决。
