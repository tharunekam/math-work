# Exact unweighted progression means at prime-power conductors

Generation 7, ordinary mathematics for the complete Sun target. The missing pointwise lower-deviation theorem is NOT proved. This round strengthens the conservative unweighted center to the natural Landau scale and identifies the exact prime-power update law; it also proves a growing-conductor obstruction to high moments centered at the actual unweighted mean.

## 1. Uniform reduced-progression input

Let L be the Landau–Ramanujan constant, and let b(m) denote the indicator of positive sums of two integer squares. Use H. Iwaniec, *The half dimensional sieve*, Acta Arith. 29 (1976), 69–95, DOI 10.4064/aa-29-1-69-95. The explicit reduced-progression formula on printed p.70 (derived there from Corollary 1) is

\[
 \sum_{m\le z,\ m\equiv l\ (k)} b(m)
 = L\,\frac{(4,k)}{(2,k)k}
 \prod_{p\mid k,\ p\equiv3(4)}(1+1/p)
 \frac{z}{\sqrt{\log z}}
 \left[1+O\left((\log k/\log z)^{1/5}\right)\right].
\]

Here (l,k)=1 and l=1 modulo gcd(4,k). We use only k divisible by 4, z large and log k=o(log z). The implied constant is absolute. [Original scan](https://matwbn.icm.edu.pl/ksiazki/aa/aa29/aa2914.pdf), printed pages 69–70 and Corollary 1 on p.73. The page images, not an OCR rendering of the fraction, were checked in this round. This is an unconditional published result, not a conjectural correlation estimate. In particular it is uniform for k much larger than every fixed power of log z.

## 2. Exact extraction for non-reduced prime-power classes

Use the physical grid and admissible shapes of bilinear-pointwise.md. Let X<=n<2X, fix a primitive phase r mod 8, all offsets s<=X^eta with fixed 0<eta<1/2, and let H(n)=sum_s b(n-s), counting physical grid cells with multiplicity. Let W=8P where P is any odd positive integer, W<=X^(1/5), log W=o(log X). Fix a progression n=alpha mod W with alpha=r mod 8. Put lambda=2 when r-s=2 mod 8, otherwise lambda=1, so m=(n-s)/lambda is odd and 1 mod 4, and b(n-s)=b(m). Its residue is a=(alpha-s)/lambda modulo W/lambda.

For each p^e exactly dividing P put v=min(v_p(a),e), using v=e when a=0. If p is inert (p=3 mod 4) and v<e is odd, b(m)=0 throughout this progression. Otherwise define g=gcd(a,P) and

\[
 G=g\prod_{\substack{p^e\parallel P,\ p\equiv3(4)\\v=e,\ e\ {\rm odd}}}p,\qquad k=W/(\lambda g).
\]

G is itself a norm: its inert exponents are all even. A norm m in the progression must be divisible by G, because in a zero class at odd precision e its valuation must be at least e+1. At a nonzero class the valuation is exactly v. Thus writing m=Gt maps all norm residuals bijectively to norm values t in the interval [(X-s)/(lambda G),(2X-s)/(lambda G)) in the SINGLE reduced progression

\[
 t\equiv l=(a/g)(G/g)^{-1}\pmod{k}.
\]

Indeed every prime in G/g is removed entirely from k; division of Gt=a modulo W/lambda by g is exact. The converse follows by multiplying by G, using the norm criterion, and reversing the same congruence. At every prime still dividing k the truncated valuation v was strictly below e, so a/g is a unit there; it is also odd. Since G=1 mod 4 and a=1 mod 4, l=1 mod 4, and k is divisible by 4. The extraction handles split primes of arbitrary valuation as well; they are not obstructions. No loss from their multiplicities is necessary.

## 3. Exact local mean formula

Define w_{p,e}(a)=1 at every split prime; at an inert prime set

\[
 w_{p,e}(a)=
 \begin{cases}
  1+1/p & v_p(a)<e\ \text{and even},\\
  0 & v_p(a)<e\ \text{and odd},\\
  1 & p^e\mid a,\ e\ \text{even},\\
  1/p & p^e\mid a,\ e\ \text{odd}.
 \end{cases}
\]

Here e=0 means weight 1. The valuation arguments can equally be alpha-s, since lambda is a unit at odd primes. Set U_W(alpha)=sum_s prod_{p^e||P} w_{p,e}(alpha-s). This is an explicitly computable nonnegative sum using only the actual exponent grid and finite local data.

Uniformly over every progression above,

\[
 \boxed{\mathbb E_{I_\alpha} H=
 \frac{2L}{\sqrt{\log X}}\,U_W(\alpha)
 \left[1+O\left((\log(2W)/\log X)^{1/5}\right)\right].} \tag{1}
\]

If U_W=0 this means EXACTLY zero, since each offset has a forced odd inert valuation.

Proof: for an offset without a forced zero, G<=W^2, k<=W and both endpoints of the extracted interval are comparable to X/(lambda G), hence go to infinity uniformly and have logs log X+O(log(2W)). Apply the reduced formula at both endpoints. The difference in endpoints is exactly X/(lambda G); since their ratio tends to 2 uniformly (s<=X^eta), the subtraction retains the relative error O((log(2W)/log X)^(1/5)). Floor/end-point corrections O(1) are absorbed: the main term for the extracted progression is at least a constant times X/(W^2 sqrt(log X)). Normalize by |I_alpha|=X/W+O(1). The arithmetic factor is

\[
 \frac{W}{\lambda G k}\prod_{\substack{p\mid k\\p\equiv3(4)}}(1+1/p)
 =\frac gG\prod_{\substack{p\mid k\\p\equiv3(4)}}(1+1/p)
 =\prod_{p^e\parallel P}w_{p,e}(a).
\]

This proves the formula for each cell. All nonzero main terms are positive and have the same uniform relative error, so summing preserves it. The use of lambda is essential to keep k divisible by 4; no unproved equidistribution at even or non-reduced classes is being used.

## 4. Sharp logarithmic scale for a conservative center

Specialize to squarefree P=prod_{3<=p<=y}p with y<=min(B,D) and F_y=(1+y/B)(1+y/D). Put C_y=prod_{3<=p<=y,p=3 mod 4}(1+1/p). In this case

\[
 U_W(\alpha)=C_y\sum_s
       \exp\left(-\sum_{\substack{3\le p\le y\\p=3(4),\ p\mid\alpha-s}}\log(p+1)\right).
\]

All weights are strictly positive. On each physical shape, the geometric mean of the common-offset exponentials, together with the already proved inequality (5) in order-coset-conservative-baseline.md, bounds U_W below by K C_y exp(-168 F_y y^(1/3))/4. The p=3 penalty is at most log 4; the remaining primes obey that inequality. This invokes the prior result with its actual rectangle factors, not independent prime marginals. Formula (1) now gives, eventually,

\[
 \boxed{\mathbb E H\ \ge\ \frac{L K C_y}{4\sqrt{\log X}}
             \exp(-168F_y y^{1/3}).} \tag{2}
\]

A further factor 1/2 may be used to ensure the center is at most half of the true mean. At y=(delta log log X/1344)^3, for fixed 0<delta<1, W=X^{o(1)}, F_y<=4 eventually, and the penalty is at most (delta/2) log log X. Thus the new uniform conservative center is at least a positive constant times (log X)^(3/2-delta) for B,D comparable to log X. This improves generation 6's (log X)^(2-log 2-delta). The limiting exponent 3/2 cannot be increased in a uniform lower bound on these progression means: averaging them over all classes in the same phase gives the unconditioned mean, and (1) at W=8 gives (2L+o(1))K/sqrt(log X). No pointwise positivity follows.

## 5. Exact local update and a growing-conductor lower-tail obstruction

The local weights have an exact consistency relation: for every e>=0 and each residue a modulo p^e, the average of the weights at the p children modulo p^(e+1) is w_{p,e}(a). This is immediate if v_p(a)<e or p is split. At an inert zero class of even precision, p-1 children have even exact valuation and weight 1+1/p, and the zero child has weight 1/p; their average is 1. At odd precision the p-1 children have weight zero and the zero child has weight 1; their average is 1/p. This includes e=0. By linearity U_W has the same exact consistency law under odd prime-power refinements, without assuming independence of offsets. This gives an explicit finite local mean model even at selected prime-power precisions where some offsets are killed. It does not show that U_W is positive at every such precision.

Take an omitted inert prime q>3, q not dividing W. No physical offset s is zero modulo q: its two summands are nonzero squares. Consequently the child n=0 mod q has U_{Wq}=(1+1/q)U_W. The average over all q children is U_W. For U_W>0, some nonzero child has U_{Wq}<= (1-1/[q(q-1)]) U_W. This deterministic identity is true for arbitrary nonnegative weights attached to the cells at W.

In the cubic-loglog squarefree setting, log W=O((log log X)^3). Fix 0<zeta<1/10 and q<= (log X)^(1/10-zeta). Formula (1) at W and Wq has relative error O(((log log X)^3/log X)^(1/5)), which is o(q^(-2)), uniformly in this range. Thus if mu_alpha is the actual mean of H on the parent progression, some child has actual mean at most (1-1/[2q(q-1)])mu_alpha for sufficiently large X. The child has relative size at least 1/(2q). Jensen on the convex function (1-t/mu_alpha)_+^(2j) proves, for ALL integers j>=1,

\[
 \boxed{\mathbb E_{I_\alpha}(1-H/\mu_\alpha)_+^{2j}
 \ \ge\ \frac1{2q}\left(\frac1{2q(q-1)}\right)^{2j}.} \tag{3}
\]

This extends the earlier fixed-modulus unweighted obstruction to growing conductors. In particular for j=(C+o(1)) log X/log log X with fixed C>0, an omitted q<= (log X)^theta, where 0<theta<min(1/10,1/(4C)), makes the RHS at least X^(-4C theta+o(1)), strictly larger than the single-exception threshold X^(-1+o(1)). Such primes exist just above the cubic-loglog cutoff for all large X by the fixed-modulus prime number theorem. In fact q comparable to y gives RHS X^(-o(1)). So a proof by these high moments centered at the actual unweighted progression mean at this cutoff is impossible. The deliberately smaller conservative center in (2) is not excluded by (3). The estimate is not a counterexample to Sun.

## 6. Remaining all-input obligation

The new formula removes fractional-moment loss and resolves progression means at finite prime-power precision. It provides an explicit model of the change under added local information and a rigorous constraint on which lower-tail center can work. It does NOT prove the needed bound on the lower tail against a conservative positive center, nor the joint central-box intersection. In particular positivity of U_W at squarefree precision is not pointwise binary norm support. A full proof must control the arithmetic beyond this mean, plus an effective threshold and finite bridge; a full disproof must exhibit an actual counterexample. No new Lean declaration or official receipt is claimed. All ten prior accepted auxiliary declarations remain unchanged.

The adjacent local exact check tests prime-power extraction, the local update law, and the rational omitted-prime inequality. It does not test or prove Iwaniec's analytic theorem, nor certify a new interval of the Sun conjecture. A separate same-run mathematical audit is archived; no independently staffed reviewer was available.
