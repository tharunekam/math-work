# A pointwise shell inequality and an adaptive quaternion search

For a 4-free input $n>1$, let $\Omega_n=\{Q\in\mathbb Z^4:\|Q\|^2=n\}$ and $T=|\Omega_n|$. Let $U_i$ count the points whose first coordinate has absolute value $2^a3^b>0$ and square $i\bmod8$. Define $V_j$ using the second coordinate and $2^c5^d>0$. These are separate one-coordinate marginals. Let $J$ count points satisfying both smoothness restrictions, with either sign for each coordinate. Thus $J>0$ would supply an actual representation. It weights different ordered and signed free-square pairs separately, unlike the exponent-quadruple count in POSITIVE_DENSITY.md.

## Proposed quantitative input

For $i,j\in\{0,1,4\}$ put
$$
 M(n)=\sum_{\substack{i,j\\ n-i-j\bmod8\in\{0,1,2,4,5\}}} U_iV_j .
$$
A pointwise inequality $T(n)J(n)\ge c M(n)$ with a positive absolute constant $c$ would suffice. This makes a quantitative assertion comparing a joint count to independently available marginals. Legendre's three-square theorem shows $M(n)>0$ throughout the core. For $n\equiv1\bmod4$ choose the single pinned coordinate 2, which leaves $n-4\equiv1\bmod4$ and $n\ge5$. The two resulting square phases 4,4 are compatible modulo 8. For $n\equiv2,3\bmod4$ the single pinned coordinate 1 gives $n-1\equiv1,2\bmod4$, and phases 1,1 are compatible. The two independent marginals therefore contribute a nonzero product even before any joint representation is known.

With a proved inequality, a deterministic algorithm could enumerate one restricted coordinate and enumerate the three-square decompositions of the residual until the other restricted coordinate is found. Arbitrary rational reflections can transport one shell point to another: when $Q\ne R$ use the reflection with normal $Q-R$. Thus a full four-coordinate route admits arbitrary intermediate roughness. A diameter bound in that unrestricted graph alone would never prove that the required subset of the shell is nonempty.

## Exact small-shell experiment

The series $\theta(z)=1+2\sum_{m\ge1}z^{m^2}$ counts one signed coordinate. Let $s_i(z)=2\sum z^{4^a9^b}$ restricted to square phase $i$, and define $t_j(z)$ with 25 in place of 9. The coefficients at $z^n$ of
$$
 \theta^4,\quad s_i\theta^3,\quad t_j\theta^3,\quad
 (\textstyle\sum_i s_i)(\textstyle\sum_j t_j)\theta^2
$$
give $T,U_i,V_j,J$. Through $N=1,048,575$ the implementation uses transform length $4,194,304>4N$ and prime modulus 998,244,353. No degree wraps. All coefficients are bounded by $T(n)\le8\sigma(n)\le8n(1+\log n)$ below the modulus. Every unrestricted coefficient was independently checked against Jacobi's exact divisor formula. All 786,431 four-free input values in this interval passed the exact integer tests $10TJ\ge M$ and $100TJ\ge9(\sum U_i)(\sum V_j)$. The latter omits the mod-8 gate. The minimum of $TJ/M$ was approximately 0.10752655, at $n=1,032,295$. At this point $T=10,890,432$, $J=224$ and $M=22,687,017,984$.

The finite check is a test of a stronger ratio, not an extension of the verified initial range of Sun's conjecture. The files shell_coupling.cpp and shell-coupling-1M.txt contain the full computation and output.

## Adversarial test of the proposed constant

The small-shell constant $1/10$ fails. The direct evaluator factors every $m-z^2$ by sieving in the coordinate $z$ at the modular square roots of $m$ and so computes $r_3(m)=\sum_z r_2(m-z^2)$. This gives the one-coordinate marginals. It computes $J$ independently by factoring the individual binary residuals. It exactly reproduced the NTT counts at 1,032,295. At the previously recorded difficult input 11,343,141,823 it found $J=448$ and $TJ/M\approx0.11201049$.

The progression $n=2,352,055\bmod 2,422,728$ was used in an earlier desk search. To test the ratio beyond that search, a separate arithmetic-progression factor sieve ranked $J$ over its 66,041 members from 40,000,000,001 to 200,000,000,000. The direct evaluator then recomputed $J$ and the marginals for the 16 smallest $J$ values, agreeing on all 16 joint counts. Four of these inputs fail $10TJ\ge M$. For example,
$$
 n=97,100,444,839,\quad T=800,283,677,184,\quad J=512,\quad M=4,631,256,584,451,072.
$$
Thus $10TJ=4,097,452,427,182,080<M$ and $TJ/M\approx0.08847388$. This is a counterexample to the numerical coupling constant; it is a represented input to Sun's problem. The data do not prove a different universal constant or a functional lower bound. The exact inputs, coefficients and integer comparison outcomes are in shell-coupling-candidates.txt and shell-coupling-candidate-ratios.txt.

## What the quaternion argument supplies

One could try to couple independently marked vectors by making them orthogonal. If $Q,R\in\Omega_n$ are orthogonal and their first coordinates have the two required absolute values, the integral icube extension theorem of Kiss and Kutas supplies a square integer matrix with first two rows $Q,R$ and mutually orthogonal rows of squared norm $n$. Its first column supplies the desired representation.

The same authors' quaternion factorization describes such a pair as $Q=\gamma\delta$, $R=\gamma\varepsilon\delta$, with $\gamma,\delta$ Hurwitz integers and $\varepsilon$ a pure Hurwitz unit. At a prime input $n$ one of $\gamma,\delta$ has norm 1. In the first case $R=(\gamma\varepsilon\gamma^{-1})Q$, and in the second $R=Q(\delta^{-1}\varepsilon\delta)$. Each conjugate is another pure Hurwitz unit. All such units are among $\pm i,\pm j,\pm k$. Multiplication by one on either side only permutes and signs the coordinates. Therefore the orthogonality graph at a prime input cannot mix different absolute coordinate multisets. Linear independence of the two one-coordinate marginal counts, or unrestricted quaternion connectivity, does not establish a lower bound for their joint count. [E. W. Kiss and P. Kutas, *Cubes of integral vectors in dimension four*, Theorems 1.2 and 3.5](https://arxiv.org/abs/1108.3113)

The analytic identity $\sum_nJ(n)z^n\cdot\sum_nT(n)z^n=\sum_nU(n)z^n\cdot\sum_nV(n)z^n$, with $U=\sum_iU_i$, $V=\sum_jV_j$, follows by multiplication of theta series. It determines convolved coefficients, while the required inequality is pointwise in $n$. No pointwise correlation bound for every $n$ has been proved here.
