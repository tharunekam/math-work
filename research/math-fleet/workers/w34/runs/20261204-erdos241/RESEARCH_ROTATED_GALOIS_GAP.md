# A rotated-character norm improves the missing-sum coefficient

Worker w34, 2026-12-05 UTC. Written finite group mathematics. Use the notation, hypotheses, and already proved signed-transform formulas from RESEARCH_GALOIS_WEIGHTED_HOLES.md. For any sequence of finite abelian B3 sets of sizes m→∞ and h missing signed sums, write t₀ for the unique positive root of 32t exp(2t)=1. Then

    liminf h/√m ≥ exp(t₀/2)/√2.

In particular the right side exceeds exp(1/100)/√2. This statement refines the subleading term in the finite-group packing bound. It gives no leading improvement for the distinct integer-interval problem.

## The weight and the defect in the low class

It suffices to examine a subsequence h/√m→C finite and positive; the preceding note excludes limits below 1/√2. Put τ=(1/2)log(√2 C)≥0. Keep πχ=wχ/(Mh) with wχ the Galois average of |Wχ|². Write Hc and Lc for the two generic frequency classes Qχ>m and Qχ≤m, respectively, where generic means 2χ nonprincipal. The exceptional π-mass is O(m^(−1/2)) and the log upper bound from it is o(1). Both Hc and Lc have masses 1/2+O(m^(−1/2)). Since log x≤x−1, the same orbital norm proof that gave C≥1/√2 gives

    D := Eπ[1_Lc (1−|Wχ|/h)] ≤ τ+o(1).                                 (1)

Indeed on Lc one may keep the factor |Wχ|/h in the upper bound for |Fχ|. The baseline log upper bound τ+o(1) thus loses at least D. The selected positive-weight terms have Wχ≠0.

Choose b∈H and rotate the character sums by defining Zχ=χ(−b)Fχ and Vχ=χ(−b)Wχ. The modulus of Z is the modulus of F. For uniform b∈H and fixed χ,

    E_b |Vχ−|Wχ||² = 2|Wχ|² (1−|Wχ|/h).

Averaging (1) and taking an appropriate deterministic b gives

    Eπ[1_Lc (Im Vχ)²] ≤ 2h² D.                                          (2)

B3 and its signed transform are preserved when translating A and H by −b, so on Lc the rotated transform reads (c−Qχ)Zχ=2Vχ+Z_{2χ} conjugate Zχ, c=2m−2. In particular

    |Im Zχ| ≤ (1+O(m^(−1/2))) |Im Vχ|/m + O(h/m^(3/2)).               (3)

The uniform estimates Qχ=O((h/m)²) on Lc and |Z_{2χ}|=O(√m) on the generic classes justify (3).

## Nonreal characters carry positive low mass

For every b, not just the selected one,

    Eπ (Im Zχ)² ≥ (m−2h)/2.                                             (4)

In fact Eπ |Zχ|²≥m and Eπ Zχ²≤2h. To obtain the latter real bound, expand Eχ χ(−2b)Fχ² |W_{uχ}|² for a fixed unit u. For each ordered x,y∈H, there are at most two ordered pairs a,a′∈A with a+a′=2b−u(x−y), by B2 with repetitions. The expansion is a nonnegative count ≤2h², then average over u and divide by h.

The subset J={χ:Zχ is not real} is invariant under the whole cyclotomic Galois group because complex conjugation commutes with it. Let n_H=π(J∩Hc), n_L=π(J∩Lc). The principal is real; the other exceptionals contribute at most O(√m) to (4) by their O(m^(−1/2)) mass and the uniform nonprincipal O(m) bound for Q. Low Q=o(1) and high Q=2m+O(√m). Thus (4) gives n_H≥1/4−o(1).

We also have n_H−n_L=o(1). Indeed a positively weighted generic Galois orbit consists entirely of nonzero Zχ. On this orbit denote its high fraction by p. Its unweighted norm gives 0≤p log(O(√m))+(1−p)log(O(m^(−1/2))), since h=O(√m). The implied constants are uniform across the orbits. Thus p≥1/2−O(1/log m). Globally the high fraction under the orbit-constant weight is 1/2+O(m^(−1/2)). It follows that the sum against π of the absolute differences |p−1/2| over generic orbits is O(1/log m), by separately bounding negative deviations and their signed total. Restrict this estimate to the invariant union J, giving the claim. Along a further subsequence let n_H,n_L→n with n≥1/4.

## Second algebraic norm

On each positively weighted orbit contained in J take the norm of Zχ−conjugate Zχ instead of the norm of Zχ. This is another nonzero algebraic integer throughout its orbit. On all other orbits keep Zχ. Therefore the π-average of the resulting logarithms remains nonnegative. On J∩Hc their log upper bounds increase by at most log 2. On J∩Lc, use (2), (3), and the triangle inequality in the conditional L² norm:

    [Eπ(|Zχ−conjugate Zχ|² | J∩Lc)]^(1/2)
        ≤ (h/m) [2(1+o(1))√(2D/n_L) + O(m^(−1/2))].

Jensen bounds the conditional logarithm by the logarithm of this root mean square. On the rest of Lc use the ordinary upper bound (1+o(1))h/m. Thus τ cannot vanish: if it did, the displayed ratio to h/m would tend to zero on a class of positive mass, driving the whole log upper bound to minus infinity. Taking limits when τ>0 yields

    0 ≤ τ+n log(4√(2τ/n)),                    n≥1/4.                    (5)

Equivalently, putting t=τ/n, the right side divided by n is t+(1/2)log(32t). This expression is strictly increasing for t>0 and vanishes exactly at t₀. Hence τ≥n t₀≥t₀/4. Since C=exp(2τ)/√2, the claimed bound follows. At t=1/50 one has 32t exp(2t)<1, so t₀>1/50 and the simpler explicit lower coefficient follows too.