# Both derivatives from the same collection of first crossings

This paper argument combines the independent [left-derivative proof](first-crossing-mass.md) with the [finite-prime derivative criterion](prime-cutoff-differentiation.md). It neither solves the pointwise arithmetic limit nor supplies a Lean verification of the analytic argument.

Fix 0<x<1, write r_m=φ(m)/m and M(t)=∏_{p≤t}(1−1/p). For each squarefree m>1 with q=P⁺(m), retain exactly the crossings r_m<x≤r_{m/q}. Give each point (q,s_m) mass 1/φ(m), where s_m=x−r_m. Its support satisfies 0<s_m≤x/q. Let C_q be the mass with that largest prime q, and let S(h) be the total mass of crossings with s_m<h. Each C_q is finite even if S(h) is infinite. All atoms and sums in this paragraph use strict crossing below x, so parents landing exactly at x are included on the next strict passage.

**Criterion.** For finite nonnegative numbers l,r, the distribution has left derivative l and right derivative r at x if and only if
```
S(h) / (h log(1/h)) → exp(γ) l,
q² M(q) C_q → x r  through all primes q.
```
In particular a positive finite two-sided derivative is equivalent to these two asymptotics for the same d=l=r. This uses a single positive arithmetic measure: its largest-prime fibres describe the right side, and its accumulated overshoots describe the left.

**Proof.** Crossings with largest prime q have total cylinder probability M(q)C_q. Equivalently one must start from a prefix value in [x,xq/(q−1)) and then select q independently with probability 1/q. In the notation of the finite-prime criterion,
```
q² M(q) C_q = J_q⁺(x)
```
exactly. Finite left and right derivatives give the respective finite-prefix limits by the rescaled-prefix comparison; the first assertion follows also from the left-derivative proof. Conversely the first limit already gives the left derivative. Its bounded local mass makes J_q⁻ bounded: on the event x(1−1/q)≤R_(q−)<x, the independent remaining Euler loss is ≤1/q with probability at least 1/2 for q large, by its mean O(1/(q log q)). Final X then lies in [x−(x+1)/q,x). The second limit bounds J_q⁺. Equation (3) of the finite-prime criterion now supplies bounded two-sided upper density, and its rescaled-prefix comparison (4) applies. Along any sequence of rescalings take a vaguely convergent subsequence. The left half of its limit is l times Lebesgue measure and there is no atom at zero, by the left derivative and the two-sided upper bound. Thus J_q⁻→xl on rescaling by q, since the negative interval is [−x,0) after rescaling and both endpoints have zero limiting mass. The two one-sided finite jump limits yield the required derivatives by the cited criterion.

**An explicit discrepancy that must be decided.** Put
```
B(h)=∑_q C_q min(1,hq/x).
```
This is the accumulated overshoot mass if, within each prime fibre, its exact mass were spread uniformly over (0,x/q). No such uniformity is assumed. If q²M(q)C_q→x d for d>0, then C_q∼exp(γ)xd log(q)/q². Partial summation with the prime number theorem gives ∑_{q≤Y}log(q)/q∼log Y and ∑_{q>Y}log(q)/q²∼1/Y. Consequently the remote fibre tail is asymptotic to exp(γ)xd/Y, and
```
B(h) / (h log(1/h)) → exp(γ) d .
```
Indeed split at Y=x/h: the part below Y is (h/x)∑qC_q and the rest is O(h). The criterion above now says exactly that the full derivative is d iff the fibre limit holds and
```
S(h)−B(h) = o(h log(1/h)).
```
This last assertion includes the requirement S(h)<∞ for sufficiently small h. Conversely the failure of either requirement for every d>0 would rule out a positive derivative at x. Merely proving uniform overshoots on each fixed fraction of a large fibre is insufficient: most of the comparison sum runs over q far below 1/h, where the fractional width hq/x tends to zero.

**Rational arithmetic.** At x=a/b put n=m/q, L=bφ(n), k=L−an. The exact crossing and window tests for h=H/V>0 are k≥0, qk<L, and VL<q(Vk+Hbn), together with q prime and q>P⁺(n). The left overshoot numerator is L−qk and its denominator is bnq. These tests cover k=0 without division by zero. Each accepted pair contributes 1/(φ(n)(q−1)). The two associated integer identities, including the upper bound on the overshoot, are checked separately in formal/FirstPassage.lean. These polynomial calculations do not decide either limiting condition.

Prime-number inputs: [Mertens product formula](https://www.numdam.org/item/JTNB_2009__21_3_523_0/); the two prime sums above also follow by partial summation of θ(Y)∼Y.
