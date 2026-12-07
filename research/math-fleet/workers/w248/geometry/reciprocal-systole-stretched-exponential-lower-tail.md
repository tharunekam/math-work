# Sharp lower tail of reciprocal marked collisions

For fixed q≥1 and C∈SL₂(ℤ/q), count distinct levels N≤n≤2N for which there exists X∈SL₂(ℤ) with X≡C modulo q, ||X||²_F=n, and a bound on M=4|X|. The cost is the true integral word length in the four signed marks. Each X yields the physical Q₈ and a principal collision described in local-quaternion-first-collision-moduli.md. The following are exact statements for this specified class of witnesses.

Put b=π²/24 and K₀=12 exp(−1−γ)/π²=0.2511339575…, where γ is Euler's constant. For every fixed 0<s<1/b and d∈ℝ the number with M≤s log n log log n+d log n is
```
N exp(−(K₀ exp(−bd)+o(1))(log N)^(1−bs)).
```
For every finite c with sufficiently large c, let F(c) be the exponent for M≤c log n in reciprocal-marked-systole-spectrum.md. Then
```
1−F(c) ~ K₀ exp(−bc)       as c→∞.
```
The classical typical coefficient for the subtractive Euclidean cost is 12/π² at denominator H, equivalently 6/π² for |X| at squared Frobenius norm n. Bettin and Drappeau's Theorem 2.5 and its discussion give the rational typical law (reference below). Here the lower-tail estimate keeps the stretched exponential and its leading constant after passing to distinct physical levels and prescribing the finite local class.

## Continued-fraction kernel and a bounded correction

Use ordinary positive digits k≥1 and marked run cost k+1. The integral positive normal form identifies its total cost with |X|+O(1), its continuant with ||X||_F up to absolute factors, and its boundedly many signed coordinate orientations as in the earlier spectrum proof. A continued-fraction prefix with successive denominator ratio x=Q'/Q∈[0,1] gets the next digit k with conditional Lebesgue probability
```
pₓ(k)=(1+x)/((k+x)(k+1+x)),    y=1/(k+x),    Q_new/Q=k+x.
```
Write P for the resulting Markov operator and μ(dx)=dx/((1+x)log 2). Changing variables on each interval [1/(k+1),1/k] proves μP=μ. For a Lipschitz function f, P contracts its Lipschitz seminorm by a factor ≤124/125. Indeed Prₓ(k≥j)=(1+x)/(j+x) increases with x, so a common quantile couples the next ratios in reverse order. The difference in the two expected ratios consequently bounds the Lipschitz change. Their mean is h(x)=(1+x)∑_{k≥1}(k+x)⁻²−1, and
```
0≤−h'(x)=∑(2+x−k)/(k+x)^3 ≤ 1/(1+x)²+x/8−1/125 ≤124/125.
```
Keep the negative k=4 term and drop all other nonpositive terms for this upper bound. Since μ is invariant, for Lipschitz f the series U_f=∑_{j≥0}(P^j f−μf) converges uniformly, satisfies U_f−P U_f=f−μf, and has norm ≤125 Lip(f). These facts eliminate all finite-prefix dependence below.

Set aₓ=1+x, bₓ=∑pₓ(k)log(k+x), hₓ=∑_{j≥1}(1/j−1/(j+x)), and cₓ=1−(1+x)hₓ. These functions are bounded Lipschitz, by termwise differentiation with a summable majorant. Their relevant means are
```
A=μaₓ=1/log 2,    B=μbₓ=π²/(12 log 2),   E=μcₓ=1−γ/log 2.
```
The second mean is the integral of −log y under μ by invariance. Integrating hₓ termwise on [0,1] gives γ by telescoping the logarithms.

## The tilted digit law

Write t>0 small, ℓ=log(1/t), u=t(Aℓ+E)/B and a_t=(A(ℓ−1)+E)/B. Uniformly in x,
```
1−∑pₓ(k)exp(−t(k+1)) = t(aₓℓ+cₓ)+O(t²(1+ℓ)),
∑pₓ(k)(k+1)exp(−t(k+1)) = aₓ(ℓ−1)+cₓ+O(t(1+ℓ)).
```
Indeed the first expression equals (1−e^(−t))[1+aₓ∑_{j≥1} e^(−tj)/(j+x)]. The sum is ℓ−hₓ+O(t(1+ℓ)), by comparing to −log(1−e^(−t)) and bounding ∑(1−e^(−tj))/j². Its derivative times t is −1+O(t(1+ℓ)), using j/(j+x)=1−x/(j+x). Differentiating the exact expression gives the second line.

Take U=U_f with f(x)=aₓℓ+cₓ−(u/t)bₓ. This f has mean zero and ||U||∞=O(1+ℓ). With H_t(x)=1−tU(x), form the likelihood multiplier
```
Lₓ(k)=exp(−t(k+1))(k+x)^u H_t(y)/H_t(x),      Zₓ=∑pₓ(k)Lₓ(k).
```
Then Zₓ=1+O(t²(1+ℓ)^5) uniformly, and p̃ₓ(k)=pₓ(k)Lₓ(k)/Zₓ is a probability kernel. To check the error, the untilted log increment has uniformly bounded moments through any fixed order. The difference introduced into its first moment by exp(−t(k+1)) is O(t(1+ℓ)²), by splitting at k=1/t. Taylor's formula for (k+x)^u gives a quadratic remainder O(u²), using k^u≤k^(1/4) for small t. Before H_t the row mass is 1−t f(x)+O(t²(1+ℓ)^3). The total variation difference of the unnormalized row from pₓ is O(t(1+ℓ)), by the triangle inequality for its two factors. Thus the potential ratio contributes t(U−P U)=t f(x), with the stated uniform error. Positivity holds for small t.

For m digits with total marked cost S_m and continuant Q_m starting at x=0, the telescoping density obeys
```
log(dP̃/dP)=−t S_m+u log Q_m+O(t(1+ℓ)+m t²(1+ℓ)^5).
```
Under P̃ the conditional means of the marked cost and denominator increment are respectively aₓ(ℓ−1)+cₓ+O(t(1+ℓ)^5) and bₓ+O(t(1+ℓ)^5). For the cost, the power tilt introduces O(u(1+ℓ)^2), by splitting the exponentially truncated harmonic sum at 1/t (or the integral test after the substitution z=tk); the bounded potential and normalization add O(t(1+ℓ)^2). The conditional second moments are O(1/t) for the cost and O(1) for the log increment. For the first bound use ∑k^u exp(−tk)≪t^(−1−u)=O(1/t) since uℓ→0. Replacing P by P̃ in the bounded Poisson identity for any of aₓ,bₓ,cₓ gives uniform drift error O(t(1+ℓ)).

For clarity, the resulting concentration estimates do not require a stationary starting measure. Over m≤C₁ L steps, sum f−μf=U_f−P U_f by inserting successive realized U_f values. The endpoint is bounded, the new conditional drift error is O(m t(1+ℓ)), and the centered sum is a martingale with bounded increments. The maximal second-moment inequality bounds its maximal stochastic remainder by O_P(√L). Apply the same inequality to the centered actual costs and log increments, with maximal remainders O_P(√(L/t)) and O_P(√L), respectively. Consequently, simultaneously for all m≤C₁ L,
```
log Q_m=m B+O(Lt(1+ℓ)^5)+O_P(√L)+O(1),
S_m=m B a_t+O(Lt(1+ℓ)^5)+O_P(√(L/t)+(1+ℓ)√L)+O(1+ℓ).
```
All implicit constants are absolute for fixed C₁. Here O_P is bounded in probability, uniformly over the indicated prefixes.

## Counting and the common scale

Put L=(log N)/2. Consider either a→∞ after N→∞ (the fixed cutoff c=2a), or the triangular regime
```
a=(s/2)log log N+d/2,                0<s<24/π².
```
The target for S_m is aL up to O(1+a). Choose t₀ via a_(t₀)=a. Explicitly,
```
t₀=2 exp(−1−γ) exp(−π²a/12),       u(t₀)−t₀a=t₀ A/B.
```
In the triangular regime t₀→0, Lt₀→∞ by a fixed positive power of L.

For the upper bound, any eligible norm window has log Q_m=L+O(1), m≤C₁L by Fibonacci denominator growth. Use the likelihood formula with t₀ and sum over these m. The total original Lebesgue mass of the eligible cylinders is at most
```
O(L) exp(−[t₀A/B−O(t₀²(1+ℓ)^5)]L+O(t₀(1+ℓ))).
```
Each cylinder has length comparable to N⁻¹, including the finitely many endpoint orientations. Thus this bounds the matrix count after multiplying by O(N); it also bounds the number of levels.

For the lower bound use t=t₀ exp(η) for positive η tending to zero, chosen larger than the errors in cost *per log denominator* in the concentration estimate. For example take a sufficiently large constant times the sum of (t₀(1+ℓ)^7)^(1/3), (Lt₀)^(−1/8), and (1+ℓ)²L^(−1/8). In the fixed-cutoff case first let N→∞ and then a→∞. Now a_t=a−(A/B)η. Stop when Q first crosses exp(L)/L^8. Fibonacci growth ensures m≤C₁L; with probability tending to one in the triangular regime, and arbitrarily close to one in the successive limits, all of the first C₁L digits are ≤L² (the uniform tilted tail has exponential factor e^(−t k), and tL grows). Thus log Q_m=L+O(log L). The maximal estimates imply that with probability at least 1/2 the stopped samples have S_m/L=a_t+o(η), allowing O(t(1+ℓ)^7) error in either regime. The integral cost remains below the requested bound after adding O_q(log L) marked steps in the tuning below. The error o(η) means along the triangular or successive limits; increasing the displayed η constant if needed gives the same strict slack.

Transferring this set of disjoint stopped cylinders back to the original measure gives mass at least exp(−[t₀A/B+o(t₀)]L). Indeed u(t)−t a_t=t A/B, η=o(1), and the uniform density normalization error divided by t tends to zero. A stopped cylinder has mass at most O(L^16/N), so there are at least N exp(−[t₀A/B+o(t₀)]L) eligible words, as log L=o(Lt₀). Finite endpoint/last-digit ambiguities are bounded. Prepend one fixed positive B₀=[[10,3],[3,1]] to put all positive matrices in its fixed row cone. Restrict to one common residue modulo q and correct on the right by a bounded positive matrix to prescribe C. As in local-quaternion-first-collision-moduli.md, tune via a power of B₀ congruent to I and a bounded multiple-of-q shear, obtaining true integral X of norm squared in [N,2N]. Initial norm is between exp(L)/O_q(L^8) and O_q(exp(L)/L^6). Tuning costs O_q(log L), adds a bounded number of shear choices and O_q(log L) exponent choices, and is reversible once those choices and the residue are fixed. Both the slack ηL and the rate Lt₀ dominate log L.

For distinct levels in the variable-cutoff regime the ordinary pointwise divisor estimate alone is insufficient. Instead, for every fixed integer p≥2 the exact two-square formula gives ∑_{N≤n≤2N}r(n)^p≪_p N(1+log N)^{C(p)}. Use Cauchy–Schwarz on τ(n−2)^pτ(n+2)^p and the prime-power injection τ(k)^(2p)≤d_(2^(2p))(k), as in reciprocal-quaternion-counts-and-slow-integral-lifts.md. Hölder then converts M matrices into at least M^(p/(p−1))/(N log^{C(p)}N)^(1/(p−1)) levels, with a constant depending on p. For every fixed p the polylogarithms have logarithm o(Lt₀). Let p→∞ after the level limit to preserve the leading deficit. The same argument applies to the successive fixed-cutoff limits (alternatively use the pointwise n^o(1) bound there).

We have thus found log(count/N)=−(A/B+o(1))t₀L in the triangular regime, and the corresponding successive-limit equivalents for F. Substitution of t₀, L and A/B=12/π² gives both stated leading constants.

## At the typical scale

For each ε>0 and each fixed q,C, at least ≫_q N/(log N)^15 distinct levels have a factor with 4|X|≤(24/π²+ε)log n log log n. Indeed o(N) integral factors in the norm window exceed this cutoff: normal-form continuants give reduced rational numbers with denominator ≤O(√N), in bounded multiplicity, and Bettin–Drappeau's typical law applies with this upper denominator bound. The factor costs differ from the ordinary digit sum by the number of digits, O(log N) by Fibonacci growth. Subtracting those o(N) matrices from the ≫_q N constructed in the previous note and applying its second-moment bound gives the assertion. The stretched-exponential law on the other side shows that virtually all eligible levels in each local class require at least (24/π²−ε)log n log log n for **every** integral factor. This last statement concerns the integral reciprocal witness, while the associated finite vertices have logarithmic word distance.

S. Bettin and S. Drappeau, *Limit laws for rational continued fractions and value distribution of quantum modular forms*, especially Theorem 2.5 and the ensuing typical subtractive cost statement, https://drappeau.perso.math.cnrs.fr/documents/LL-cfrac.pdf. The accompanying small script independently checks the stationary digit law and the two constants in its exponentially tilted first moment; the proof of the limits is analytic.
