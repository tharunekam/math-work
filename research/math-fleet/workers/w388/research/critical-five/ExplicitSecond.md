# Explicit count for the second family of switches

Let (P) be the primes congruent to 2 or 3 modulo five and let (Y_P(x)) be the maximum number of consecutive sites covered by one residue for each such prime up to (x). The construction in [SecondSwitch.md](SecondSwitch.md) gives

$$
\liminf_{x\to\infty}\frac{Y_P(x)}x\ \geq\ \frac{28\,424\,099}{64\,600\,000}.
$$

This paper deduction uses the unconditional complexity-two case of the prime linear-forms theorem and the main-family matching proved in [SwitchSaturation.md](SwitchSaturation.md). The exact rational operations, coefficient ranks and local counts at the tested primes are reproducible with `python3 verify_second_switch.py`. The unrestricted order of (Y) in Erdős 687(i) remains open.

## Shared-prime systems

Use the rectangle (0.060x<p<0.061x), (0.90x<a<0.91x). Require (p=2,a=3) modulo 5 and (p=1,a=2) modulo 101. Write (b=a-10p,c=30p-a), and require all four coordinates to be prime. Their four vertex families are disjoint by the intervals and congruence classes in [SecondSwitch.md](SecondSwitch.md). A simultaneous choice of switches is a matching in this four-partite hypergraph. Let (M=505).

To count ordered pairs of edges sharing a specified prime (z), use the variables (z,u,v), with (u) the other free coordinate in the first edge and (v) its counterpart in the second. The remaining three forms in each edge are given below. All four changes of variables are unimodular.

| Shared (z) | Three remaining forms |
| --- | --- |
| (p) | (u,u-10z,30z-u) |
| (a) | (u,z-10u,30u-z) |
| (b) | (u,z+10u,20u-z) |
| (c) | (u,30u-z,20u-z) |

The original four-form system has Cauchy–Schwarz complexity at most two since no two directions are proportional and three singleton classes suffice for each form. The seven-form systems also have complexity at most two. For the shared form, partition the other six into three pairs, each joining the two arms. Their independent (u,v) components prevent any pair from spanning (z). For a private form, take (z) and the three forms on the other arm together, with the other two forms on its own arm as singletons. None of these three classes spans the form. Passing to any of the fixed progression coordinates preserves this rational nonspan. Corollary 1.7 of Green and Tao therefore supplies all edge and ordered-pair asymptotics on the convex real regions. All prime coordinates are bounded above and below by positive multiples of (x), so deweighting gives one factor (1/\log x) per form. Diagonal repeated edges contribute (O(x^2)), negligible on the pair scale (x^3/(\log x)^7). [Green and Tao, *Linear equations in primes*, Corollary 1.7](https://annals.math.princeton.edu/2010/171-3/p08)

## Local factors

At a prime (l\nmid M) the transformed coordinate lattice is unrestricted. Conditional on a nonzero shared residue (z), the fraction (F_l) of allowed private values (u) is independent of (z) by homogeneous scaling. There are ( (l-1)l F_l) good edge vectors and ((l-1)l^2 F_l^2) good ordered-pair vectors. Thus with (v_l=1-1/l), the edge factor is (v_l F_l/v_l^4) and the pair factor is (v_l F_l^2/v_l^7). The square of the former divided by the latter equals 1. The common factors are positive. For (l>3) there are at most three forbidden private values per nonzero pivot, for the small primes one may take (p=a=1mod 2), and (p=1,a=2mod 3). At each (l\mid M) every affine-coordinate assignment is locally nonzero in every form, giving the ratio (v_l^{-1}). The progression lattices have covolume (M^2) and (M^3) in the edge and shared-pair integral. Taking the quotient thus supplies exactly (1/\varphi(M)=1/400). Local conditioning does not assume independence across two unrestricted prime coordinates.

## Real factors and matching

Let (U=1/1000,V=1/100) and (I=UV=1/100000). The squared slice volumes for shared (p,a) are (J_p=UV^2,J_a=VU^2). For a coordinate (\pm(a-tp)) with (t=10) or 30, the overlap of intervals with lengths (tU,V) increases linearly, is constant, then decreases linearly. Dividing its square integral by (t^2) gives

$$
J(t)=\frac{\min(tU,V)^2}{t^2}\left(\max(tU,V)-\frac{\min(tU,V)}3\right).
$$

The total (J=J_p+J_a+J(10)+J(30)=323/2700000000). Giving the edges independent continuous priorities and keeping each edge that comes first among its incident edges gives a matching. Its expected size is at least (|E|^2/\sum_v d_v^2) by Cauchy–Schwarz. The above asymptotics evaluate this lower bound at ((c_2+o(1))x/\log x) with

$$
c_2=\frac{I^2}{400J}=\frac{27}{12\,920\,000}.
$$

Each selected secondary switch supplies one fresh external singleton after protecting the two possible private sites. The main switches at height ((1.1+d)x) cover all but ((6d/11+O(\tau)+o(1))x/\log x) external singletons. Their reserved modulo-101 recipient classes preserve the main matching slack. Fix (0<d<11c_2/6) and choose a sufficiently small positive endpoint margin (\tau) and link thickness as in the main matching. The two disjoint families then cover all sites for sufficiently large (x). Taking (d\uparrow 11c_2/6) gives (11/25+11c_2/15=28424099/64600000) in the displayed liminf.
