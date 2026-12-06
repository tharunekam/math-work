# Effective bounds for the binary and regular square classes

Every resonant curve in ResonantSquareHeight.md with odd h≥13 admits a finite test, independent of the size of the eligible parameter T, for every positive input x such that both (1+Ax)(1+Ex) and (1+Ax)(1+Ex)(1+Cx) are squares. All possible signed Pell indices satisfy |s|<80(h+1).

For each odd 13≤h≤1001 only the two prescribed adjacent inputs can occur in that sector for all sufficiently large eligible integers T. The finite set of exceptional T is effectively computable for each h. On 88 individual previously tabulated fibers, including examples at h=7, the two adjacent inputs give the complete sector at every positive input height. The regular square-class result below also applies to arbitrary positive triples with an integral regular input.

## Simultaneous rational approximation

We use Bennett's explicit simultaneous approximation theorem for the three offsets 0,u,v, with 0<u<v; the reflected offsets −v,−u,0 obey the same estimates. With N>v⁹ and distinct offsets a₀<a₁<a₂, choose any common positive denominator q. For rational approximations pᵢ/q to √(1+aᵢ/N), the largest error exceeds (130Nγ)⁻¹ q^{−λ}, where
\[
 \lambda=1+\frac{\log(33N\gamma)}
 {\log(1.7N^2/\prod_{i<j}(a_i-a_j)^2)}.
\]
The explicit γ is at most v³: its numerator is the fourth-degree product of the squared full span and the squared larger gap, and its denominator, the full span plus the larger gap, is at least v. Also the unsigned product of the three differences is at most v³. In particular N≥(33v)¹² implies λ≤11/6: the numerator is at most (5/4)log N and the denominator is at least (3/2)log N. For the zero offset take its approximating numerator equal to q. See M. A. Bennett, *On the number of solutions of simultaneous Pell equations*, J. Reine Angew. Math. 498 (1998), 173–199, Theorem 3.2. [The stated constants in Dujella and Fuchs, Lemma 15](https://math.sbg.ac.at/fuchsc/publ/dioeul2.pdf#page=18).

## The regular square class on a general curve

Suppose 0<a<b<c and r=(c−a−b)/(ab) is a positive integer. Put L=(1+ar)(1+br)=1+cr. For a positive integer x in the same three square classes as r, let u,v,w be the positive rational square roots of the respective ratios of 1+ax,1+bx,1+cx to their values at r. The three numbers Lu,Lv,Lw are integers because 1+ar and 1+br divide L. Direct expansion gives
\[
 u^2-(1-b/c)w^2=b/c,\qquad v^2-(1-a/c)w^2=a/c.
\]
If c≥(33b)¹², the two square roots on the right comparison exceed 1/2. With q=Lw, the rational approximants Lu/q and Lv/q have errors less than 2b L²/(c q²). Applying Bennett with N=c and offsets −b,−a,0 yields
\[
 q^{2-\lambda}<260\gamma bL^2 .
\]
Here L=(c−a)(c−b)/(ab)<c² and 260b⁴<c^{1/3}. We conclude q<c²⁶ and x=(q²/L−1)/c<c⁵¹. This covers every positive integral input in the prescribed three square classes.

## The full binary-product sector in the resonant family

Use the notation of ResonantSquareHeight.md. In particular H=h², B=(H−1)/2, g=h(H−1), a=gA, b=gE, N₀=1+2HE and j=−(h+1)/2. Write α=N₀+√(ab). The signed recurrences give PⱼPⱼ₊₁=N₀+aw and QⱼQⱼ₊₁=N₀+bw. Also gC=uⱼ+uⱼ₊₁+2w. Hence with S=|Pⱼ+Pⱼ₊₁|/g and T'=|Qⱼ+Qⱼ₊₁|/g we have
\[
 S^2=AC+A/H,\qquad {T'}^2=EC+A/H.
\]
Indeed the extra term in both numerator squares is 2(N₀+1) and 2(N₀+1)/g²=A/H.

The binary-orbit theorem gives x=(Pₛ²−1)/A for every x in the sector, and all three individual factors are squares. Let P,Q,W be their positive square roots. Approximate S/√(AC) and T'/√(EC) by SP/(AW) and T'Q/(EW), using the common integral denominator q=gAEW. The targets are √(1+E/N) and √(1+A/N), with N=HEC. For the first difference, subtract the squares of P/W and √(A/C). This gives (1−A/C)/W². Division by their sum and multiplication by S/A bounds the absolute error by (S/√(AC))(C/A)/W²<2C/(AW²). The E comparison has the same bound since E>A. Thus in both cases the error is at most 2Cg²AE²/q². It follows that
\[
 q^{2-\lambda}<260N\gamma Cg^2AE^2 .
\]

For h≥13, the negative Pell recurrence yields
\[
 C>u_j/g>(4N₀^2-3)^{(h-1)/2}/g>N₀^{h-1}/g>(33E)^{12}.
\]
Here u₋₁≥1 and the ratio of successive negative-index inputs after u₋₁ exceeds 4N₀²−3, as in ResonantSquareHeight.md. For the last inequality use N₀>2h²E, h−1≥12, and (2h²/33)¹²>g. Consequently λ≤11/6. Every factor g,H,A,E is below C; in particular g<C follows from the same growth estimate and E≥H−2. Since C>260 and γ≤E³, the displayed bound gives q<C⁷⁸, hence x<C¹⁵⁶.

For all signed s the exact diagonalization is
\[
 P_s=\tfrac12(1+\sqrt{A/E})\alpha^s+\tfrac12(1-\sqrt{A/E})\alpha^{-s}.
\]
It gives Pₛ≥α^{|s|}/(4E), using E−A≥1. At j we also have Pⱼ≤α^{|j|}. The inequalities w²=uⱼuⱼ₊₁+1≤uⱼ² and uⱼ₊₁<uⱼ give gC≤4uⱼ<4α^{h+1}/a, so C<α^{h+1}. Now α^{2|s|}≤16E²Pₛ²=16E²(1+Ax)<32C¹⁵⁹<C¹⁶⁰. This proves |s|<80(h+1) uniformly in every eligible T.

## The exceptional parameters are effective

At the eligible base parameter T₀=1+2H, the coefficients simplify to A=4(H+1) and E=H²−H−1. For every odd 13≤h≤1001 the verifier evaluates 1+C(T₀)xₛ(T₀) at every integer |s|<80(h+1) except 0,j,j+1. It eliminates all 40,231,620 candidates using 186,219,265 modular tests, with every needed prime at most 241. The two-term recurrence has determinant one, so reduction by its exact period handles either sign of s. All known indices are verified to survive each prime used.

For any fixed h and s≠0, xₛ(T) is a polynomial: modulo A the recurrence has Pₛ≡(−1)ˢ. Its degree is even and its leading coefficient is a rational square, since Pₛ has positive degree and A has square leading coefficient 1/h². In detail, P₁ and P₋₁ have nonzero leading coefficients from N₀±a as B>h, and Pₛ₊₁=2N₀Pₛ−Pₛ₋₁ gives the degree in either direction. The known adjacent identity 1+Cxⱼ=(uⱼ+w)² then gives a rational square leading coefficient for C as well. Hence 1+Cxₛ has even degree and rational square leading coefficient. A failed square residue at the integer T₀ implies that this polynomial is not a square over the rationals.

For completeness, let F have these degree and leading-coefficient properties. Its positive square root at large T has a rational polynomial part Q(T), obtained by successive leading-term subtraction, with √F−Q=O(1/T). If F is not a polynomial square, F−Q² has only finitely many integral roots. Outside those roots and for T large enough that |√F−Q| is less than the reciprocal of a common denominator of Q, F(T) cannot be an integer square. The computation of Q, a root bound for F−Q², and a coefficient bound on |F−Q²|/(√F+Q) give an effective threshold. Applying this to the finite list of s proves the claimed asymptotic result. Neither a specialized rank bound nor a function-field rank classification is needed.

For the 1,483 previously tabulated fibers, a second verifier tests N>20E⁹ and finds an integer J with (N/(20E⁹))ᴶ≥2N². Indeed 2−λ≥log(N/(20E⁹))/log(2N²), so x<10^(2Jd), where d is the decimal length of the positive integer 260 N E³ Cg² A E². On 88 fibers the largest resulting exponent is 14,892, below the established 5,000,000-digit cutoff for the signed binary orbit. The two adjacent inputs therefore exhaust that sector at all heights on each of the 88 fibers. Inputs in other square classes have separate evidence.

W122 supplied the resonant family, the signed binary-orbit theorem and the earlier finite orbit computation. W100 derived these Bennett specializations, the uniform index and finite-parameter consequences, and the independent base-specialization residue census.
