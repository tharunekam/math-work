# An exact zero-derivative criterion with primes only through h^(−17/30)

Let μ be the log-coordinate law of the Euler product, let ν_P be the law cut off at p≤P, and fix y>0. The CDF of μ has derivative zero at y if and only if

    ν_(h^(−17/30))([y−h,y+h]) = o(h)    (h↓0).

Since y=−log x is a smooth change of coordinates with nonzero derivative for x∈(0,1), this is also an exact criterion for zero derivative of the totient-ratio CDF at x. The test uses one symmetric interval and covers every interior centre. It tests for the value zero; the earlier [two-half-window result](../20261205T0610Z-fixed-power-prefix/fixed-power-half-window.md) gives an equivalence for any specified finite derivative at exponent 30/43. Both leave the question of a finite positive derivative open.

Write a=30/43, b=17/30, H=1/h, and put

    D(r)=max{μ([y−r,y])/r, μ([y,y+r])/r},
    M(h)=sup_{2h≤r≤C hᵇ} D(r).

Here C is fixed sufficiently large to cover the two half intervals and their enlargements below. The full law is continuous. We prove a recurrence of the form D(h)≤o(1)+ρM(h) for all sufficiently small h for one fixed ρ<1. Localizing the upper endpoint of this supremum matters for the final limit.

## Removing the largest primes

Choose fixed exponents a<c<d<1 and a small positive constant ε. Use either unit half-window I=[−1,0] or [0,1], write I_h=y+hI, and enlarge on its left by εh to obtain J_h, of length (1+ε)h. For the full-law probability of I_h with at least one selected prime Hᵈ<p≤H, the [prime deletion argument](../20261205T0610Z-fixed-power-prefix/fixed-power-prefix-derivative.md), including its [endpoint extension](../20261205T0610Z-fixed-power-prefix/fixed-power-half-window.md), gives the upper bound

    h [log(1/d)+o(1)] M(h).                                              (1)

We detail the coefficient. Deleting a selected p costs odds (p−1)⁻¹ and translates I_h left by log(p/(p−1)). Up to H/(log H)² the nonterminal inverse-prime kernel integrates against the one-sided cumulative μ([y−u,y])≤uM(h). The translated windows for both choices of I lie below y there. The original middle-kernel proof integrates 1/[(q−1)log q] over q, giving log(1/d)+o(1); using the one-sided cumulative removes the factor of two supplied by a symmetric bound. Its lower-end or upper-end terms are O(1/log H). Here d>a, so the short-interval prime number theorem applies with a strict exponent margin. The O(log log H) terminal dyadic bins cost O(hM(h)log log H/log H). All cumulative radii in these estimates are between 2h and C hᵇ, after enlarging the radii in the terminal boxes to max(2h,C₁/q). Equivalently, for every positive prescribed slack, (1) holds with that slack in place of o(1) at all sufficiently small h.

Let W_H be the sum of the shifts from primes p>H. For a full hit with W_H>εh, delete one prime p>H in the first-moment inequality for 1_(I_h) W_H. The shifted window lies in [y−C₁h,y+C₁h] for fixed C₁≥2. The estimate ∑_(p>H) log(p/(p−1))/(p−1)≪1/(H log H) gives probability O_ε(hM(h)/log H). With W_H≤εh and no mark between Hᵈ and H, the prefix through Hᵈ must lie in J_h. By independence, its contribution is at most (d+o(1))ν_(Hᵈ)(J_h). This yields

    μ(I_h)/h ≤ (d+o(1))ν_(Hᵈ)(J_h)/h + [log(1/d)+o(1)]M(h).              (2)

Only upper bounds have been used so far. None requires a priori boundedness of D.

## Removing the intermediate primes

Fix a partition b=t₀<t₁<⋯<t_N=d containing c as a partition point and cutoffs Z_i=H^(t_i), except that Z₀=(2h)^(−b). The factor 2^(−b) deliberately matches the input window at scale 2h. In ν_(Hᵈ)(J_h), classify histories by the highest occupied band (Z_(i−1),Z_i], or by the absence of all those bands. Skipping every band above i contributes a factor tending to t_i/d by Mertens. For t_i≤c the probability in ν_(Z_i) that J_h is hit with at least one prime in band i is at most

    h(1+ε)[log((2t_i−1)/(2t_(i−1)−1))+o(1)] M(h).                        (3)

This is the [short-interval sieve estimate](smaller-cutoff-sieve.md) with its coarse prefix bound localized. For u between (1−o(1))/Z_i and (1+o(1))/Z_(i−1), the omitted log-shift T has expectation O(1/(Z_i log Z_i)). Put ε_i=(log Z_i)^(−1/2). Independence and Markov give

    ν_(Z_i)([y−u,y]) Pr(T≤ε_i u) ≤ μ([y−u,y+ε_i u]) ≤ (1+ε_i)uM(h).

Indeed ε_i u≫h uniformly because t_i≤d<1, and even the largest u is ≤C hᵇ. Hence the coarse upper bound is (1+o(1))uM(h). Partial integration against the decreasing function 1/[u log(h/u²)] proves (3) with the stated coefficient even if M(h) grows. All relative errors tend to zero for the chosen finite partition. The constant factor in the bottom cutoff changes logarithms by O(1) and none of the limits.

For bands with t_(i−1)≥c, improve the logarithmic coefficient in (3) to log(t_i/t_(i−1)). At ordinate z=y−u, away from the two multiplicative edges, let q=(1−exp(−u))⁻¹. The inverse prime window has length (1+o(1))(1+ε)h q(q−1). Because 2−1/c>17/30, the uniform prime number theorem of Guth and Maynard gives weighted prime count (1+o(1))(1+ε)h q/log q. A fixed dyadic band at either edge contributes O(hM(h)/log H) using Brun–Titchmarsh as in (3). In the middle integrate the decreasing kernel q/log q against the same coarse prefix cumulative. The endpoint terms are O(1/log H), and substitution in the ordinary integral gives ∫ dq/[(q−1)log q] = log(t_i/t_(i−1))+o(1). This use of a number theorem concerns the prime counting kernel only. The prefix measure being integrated merely satisfies its one-sided upper bound. [Short-interval prime theorem, Corollary 1.3](https://annals.math.princeton.edu/2026/203-2/p06)

The history with no intermediate prime contributes a multiple of ν_(Z₀)(J_h). Since J_h⊂[y−2h,y+2h] for ε<1, the hypothesis at radius 2h makes it o(h). In (2), each band i now has weight tending to t_i after the outer no-mark probability and the higher-band no-mark probabilities are multiplied. Thus a fixed finite partition gives a coefficient of M(h) that can be taken arbitrarily close from above to

    log(1/d) + (1+ε)[∫_b^c 2t/(2t−1) dt + ∫_c^d 1 dt].

The first integrand arises from the upper Riemann sums t_i log((2t_i−1)/(2t_(i−1)−1)); the second arises from t_i log(t_i/t_(i−1)). Sending c↓a, d↑1 and ε↓0 in this numerical expression gives

    1−b + (1/2)log((2a−1)/(2b−1)).

At b=17/30 it equals 13/30+(1/2)log(255/86)<1, since exp(17/15)>255/86 by its fourth-degree Taylor lower bound. The limiting parameters are used only to choose constants. First fix c,d,ε in the strict ranges with enough margin, then a sufficiently fine finite partition, and finally sufficiently small h. This yields a fixed ρ<1.

## Passing to the zero limit

The small o(1) term is bounded. On an initial compact interval of positive radii D is bounded by the trivial mass bound. Induct down dyadic shells using the lower endpoint 2h of M(h). Equivalently, choose an upper bound at least the initial bound and at least sup|o(1)|/(1−ρ). Every successive shell respects it. Thus D is bounded down to zero. Let L=limsup_(h↓0)D(h). Since the upper endpoint C hᵇ of the supremum tends to zero, the recurrence implies L≤ρL. Hence L=0, which gives both one-sided derivatives zero.

Conversely, suppose the full CDF has derivative zero. With any fixed 0<b<1, absence of marks between Hᵇ and H has probability tending to b, and the tail W_H≤h has probability tending to one. These events are independent of ν_(Hᵇ). A prefix in [y−h,y+h] on their intersection gives a full hit in [y−h,y+2h], whose probability is o(h). Thus the prefix probability is o(h). The sufficient direction above applies in fact for every fixed b∈(1/2,a] for which 1−b+(1/2)log((2a−1)/(2b−1))<1. This argument neither assumes nor establishes a positive derivative anywhere.


## One exact rational sum per dyadic scale

It suffices to assume the prefix little-o condition just for h=2^(−k). In the proof for arbitrary h, choose a dyadic h_j in [2h,4h) and set Z₀=h_j^(−b). The no-band term is bounded by the assumed symmetric prefix probability at h_j, which is o(h) because h_j<4h. This constant-factor variation of the bottom cutoff preserves all estimates in (3), uniformly. The upper endpoint of M(h) can be enlarged by a fixed factor. Conversely a full derivative of zero controls the prefix on every scale and in particular on these dyadic scales.

The same argument works entirely with rational, ratio-coordinate windows at a rational x=A/B in (0,1). Let H=2ᵏ and P be the largest integer such that P³⁰≤H¹⁷. For a subset S of the primes ≤P write m=∏_(p∈S)p. Compute

    Z_k = H / (∏_(p≤P)p) ·
          ∑_(S : −Bm ≤ H[Bφ(m)−A m] < Bm) ∏_(p≤P, p∉S)(p−1).

Then F′(A/B)=0 exactly when Z_k→0. Indeed Z_k/H is the exact prefix probability of [x−1/H,x+1/H). For use in the forward proof, match an arbitrary log scale h to a dyadic ratio radius h_j between 4h and 8h. Exponentiation maps J_h into the interior of this ratio interval for all small h, uniformly for the two half-windows. The constant change in cutoff is harmless as above. For the reverse implication, a vanishing full derivative bounds the prefix mass in this ratio interval by o(1/H), by smoothness of the coordinate change and the independent no-mark/tail argument. The conventions at the two rational endpoints are immaterial to this proof because matched intervals have slack. [Exact finite computations for three centres](exact-smaller-prefix-receipt.json)

At a finite positive derivative, the [smaller-cutoff lower bound](smaller-cutoff-sieve.md) instead forces liminf Z_k>0. Consequently a subsequence Z_k→0 rules out a finite positive derivative at this centre; establishing F′=0 by this criterion requires convergence to zero through all k.

The [independent proof audit](zero-criterion-17-30-review.md) also proves the strict left-half variant in log coordinates. The full left derivative is zero if and only if the same prefix gives [y−h,y) mass o(h). The excluded centre matters when a prefix has an atom there. This tests the right derivative in the original totient-ratio coordinate.
