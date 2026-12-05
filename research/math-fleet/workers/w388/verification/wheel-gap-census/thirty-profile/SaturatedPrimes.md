# Saturated primes in every shortest admissible tuple

Fix \(0<\delta<\delta_*=(1+e)^{-1}\). For every sufficiently large \(k\), let \(A\subset[0,H]\) be a normalized admissible \(k\)-tuple of the least possible diameter \(H=H(k)\). Call \(p\) saturated when \(A\bmod p\) occupies \(p-1\) classes, and write \(P(A)\) for the product of all these primes. There are positive constants, uniform in the minimizing tuple, such that
\[
                 P(A)\ \ge\ \exp(c_\delta k^\delta).
\]
Here is also a statement for two arbitrary minimizing shapes \(A,B\). Out of all residue classes \(s\) modulo the primes through \(2k\), the fraction on which \(A\cup(s+B)\) is admissible is at most \(\exp(-c_\delta k^\delta)\). This assertion treats each fixed pair of shapes uniformly; a statement about their union also depends on the number of shortest shapes.

## Forcing a quantitative supply of saturated primes

Any omitted site \(u\in[0,H]\setminus A\) makes \(A\cup\{u\}\) inadmissible. Otherwise, dropping its smallest element gives an admissible \(k\)-tuple of diameter strictly below \(H\). A prime witnessing inadmissibility must be saturated for \(A\), and \(u\) belongs to its unique missing class. Every saturated prime is at most \(k+1\).

Let \(\max(\delta,1/4)<\eta<\delta_*\) and \(y=k^\eta\). For every \(p\le y\), sieve one class omitted by \(A\). Write \(X=H+1\). The classical large-sieve diameter bound gives \(H\ge(1/2-o(1))k\log k\). Taking the first \(k\) primes above \(k\) as an admissible tuple gives \(H\le(1+o(1))k\log k\). Thus \(\log X\sim\log k\). [Polymath8 retrospective and the large-sieve diameter bound](https://terrytao.wordpress.com/2014/02/07/new-equidistribution-estimates-of-zhang-type-and-bounded-gaps-between-primes-and-a-retrospective/)

Apply the dimension-one lower linear sieve to \([0,H]\) with level \(D=X/(\log X)^3\). For a squarefree product of sieve primes, CRT identifies simultaneous row hits with one residue class, so the counting remainder has absolute value at most one. The lower Rosser weights have absolute value at most one and are supported at moduli \(\le D\); the total remainder is \(O(D)=o(k)\). The dimension-one density is \(V(y)=\prod_{p\le y}(1-1/p)\sim e^{-\gamma}/\log y\). With \(s=\log D/\log y\to1/\eta\in(1+e,4)\), the lower function is \(f(s)=2e^\gamma\log(s-1)/s\). The choice of closed or open prime endpoint has no effect on this asymptotic. Hence the number of remaining sites is at least
\[
  X V(y)(f(s)-o(1))-O(D)
       \ \ge\ \big(\log(1/\eta-1)-o(1)\big)k .
\]
The coefficient exceeds one. All \(k\) original points survive. Every one of the \(\gg_\eta k\) surviving extra sites must occupy a missing class at a saturated prime \(p>y\), because the missing class at every smaller saturated prime has already been removed. A row at \(p>y\) covers at most \(H/y+1=O(k^{1-\eta}\log k)\) sites. The number of distinct saturated primes above \(y\) is therefore \(\gg_\eta k^\eta/\log k\). Multiplying them proves the product bound, even with exponent \(\eta\) in place of the stated \(\delta\). [Iwaniec, Rosser's sieve, Acta Arithmetica 36 (1980)](https://doi.org/10.4064/aa-36-2-171-202)

## Translations of two shortest shapes

First take identical shapes. At a saturated prime \(p\), the single missing residue of \(A\) must equal its translate by \(s\) for \(A\cup(s+A)\) to omit any class. Consequently \(P(A)\mid s\). When a true 29-prime style equality is generalized to \(m=k-1\) new primes, and the two normalized minimizing arms are reflections of each other, their physical survivor patterns are translates of the same shape at displacement \(s=Y(z)+1\). If \(x\ge k+1\), all of the saturated primes are old rows. Thus a tight gain of this form forces \(Y(z)+1\ge\exp(c_\delta k^\delta)\). Using the established polynomial upper bound for \(Y\), reflected tight arms are impossible whenever \(k/(\log z)^{1/\delta}\to\infty\). More generally, an appropriate sufficiently large constant suffices in this comparison. The published bounds are stronger than the polynomial estimate needed here. [Canonical formulation and references for Erdős 687](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB687%C2%BB/)

For arbitrary \(B\), each residue modulo \(p\le k+1\) contains at most \(1+H/p\) of its \(k\) sites. Hence \(|B\bmod p|/p\ge k/(p+H)\gg1/\log k\), uniformly in \(B,p\). At each saturated \(p>y\) of \(A\), admissibility of \(A\cup(s+B)\) forbids exactly \(|B\bmod p|\) classes of \(s\): its unique missing residue must escape \(s+B\). Independence over these distinct prime moduli gives
\[
 \Pr_s(A\cup(s+B)\ {\rm admissible})
       \ \le\ (1-c/\log k)^{c_\eta k^\eta/\log k}
       \ \le\ \exp(-c_\delta k^\delta).
\]
The wheel in the probability is squarefree and contains all primes in question. Restricting to even shifts changes this bound by at most a factor of two. For the number \(T_k\) of normalized minimizing shapes this gives an unconditional bound \(T_k^2\exp(-c_\delta k^\delta)\) on the fraction of all tight equality phases, after the change of variable \(s=d+H\). No subexponential estimate for \(T_k\), equidistribution of actual maximizer separations, or solution for \(Y(x)\) follows from this deduction alone.

François Brunel’s manuscript already uses the reduced-residue variance, and his Lean development includes **Variance687.variance_bound**. His linear-sieve and admissible-diameter estimates are precedents. The present argument applies the classical sieve to sites excluded from an inclusion-maximal shortest tuple and then to the permitted translation of its second arm. No priority is claimed. The maximality-to-divisibility step and the explicit cutoff \(\delta_*\) received a separate mathematical review. This note records paper mathematics. [Brunel, variance on a random early prefix](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L1969-L2014)
