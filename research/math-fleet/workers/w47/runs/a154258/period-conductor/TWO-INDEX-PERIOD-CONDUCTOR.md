# A sublinear bound for prime divisors of a Fibonacci covering period

Suppose a family of k distinct odd primes P, with one prescribed shift residue c_p modulo each p, covers every admissible index pair (s,t) for one fixed input parity. Covering a pair means F_s+F_t²=c_p modulo p for at least one p in P. The admissibility of a pair is determined by the two indices modulo 6. Assume the cover is inclusion-minimal. Write T_p for the full Fibonacci pair-state period modulo p and D=lcm(6,(T_p)_{p∈P}).

Let q≥7 be a prime divisor of D, e=v_q(D), w_p=v_q(T_p), and H_k=Σ_{a=1}^k 1/a. Put A=3·32^(1/3) and B=48·196/195. Then

    e < A k/(q^(4/3)−1) + B H_k/(q−1).

In particular

    1 ≤ A k/q^(4/3) + B H_k/q,
    q ≤ max((2A k)^(3/4), 2 B H_k).

The second line gives q=O(k^(3/4)). For q tending to infinity, every such cover also satisfies k ≥ A^(−1) q^(4/3)(1−O((log q)/q)). Indeed this is immediate if k>q², and otherwise H_k≤1+2log q in the first inequality. These assertions apply to a full admissible-index cover. Selecting a minimal subcover is necessary before using its period. A period coming only from redundant primes in an enlarged family is unrestricted by this argument.

## Varying both indices within a period layer

Fix 0≤j<e. Put L=D/q^(e−j), Q=q^(e−j). Then 6 divides L. The inactive subfamily with w_p≤j is proper, since some w_p=e. Inclusion minimality provides an admissible pair (s₀,t₀) avoided by every inactive prime. The Q² indices

    (s,t)=(s₀+L u,t₀+L v),    0≤u,v<Q,

remain admissible and are still avoided by that entire subfamily, since each inactive T_p divides L. They must all be covered by active primes. We bound their individual contributions, counting the full square with multiplicity if the functions happen to repeat.

An active p cannot equal 3 or 5 because T_3=8 and T_5=20. For p≥7, choose a root α of X²−X−1 over the algebraic closure of F_p, and put β=−α⁻¹, w=α−β, w²=5. The Fibonacci state transition matrix is diagonalizable and the initial pair with its successor spans F_p², so T_p=lcm(ord α,ord β)=lcm(ord α,2). If its characteristic polynomial splits, ord α divides p−1. Otherwise Frobenius interchanges α,β and α^(p+1)=−1. In particular q^(w_p) divides p−1 or p+1. An active p therefore also differs from q. All prime-to-q factors of ord α divide L. For active p, α^L and α^(2L) both have order m=q^(w_p−j).

The coordinates X=α^s and Y=α^(2t) range independently over cosets of μ_m, every coordinate pair occurring exactly (Q/m)² times. Writing ε_s=(−1)^s and ε_t=(−1)^t, the two signs are fixed because L is even. Binet's formula gives

    Y+Y⁻¹+wX−wε_s X⁻¹=5c_p+2ε_t.

The rescaling that moves the two coordinate cosets to μ_m² preserves the ratio of the products of opposite coefficients. Here the ratio is −5ε_s, which differs from 1 in every active characteristic. This makes the absolutely irreducible curve estimate uniform in the residue c_p.

## Geometry and its characteristic-dependent estimate

More explicitly, after a scalar multiplication and a constant coordinate scaling, the Laurent equation has form Y+Y⁻¹+U X+V X⁻¹=C with UV≠1 and all four coefficients nonzero. This further change of coordinates is used only to establish the geometry. Multiplying by Y gives a monic quadratic of constant term one over K[X,X⁻¹], where K is algebraically closed. A splitting in K(X) would yield two Laurent-unit roots λX^d and λ⁻¹X^(−d), by integral closure and their product. Matching the nonconstant exponents forces d=±1 and matching the coefficients forces UV=1. Thus the curve is absolutely irreducible for all C. Its defining irreducible Laurent polynomial has four distinct nonconstant terms, which also excludes every translated one-dimensional subtorus, whose Laurent equation is a primitive binomial.

The closure in P¹×P¹ has bidegree (2,2) and geometric genus at most one. It meets the boundary at just the four corners, each smooth with two nonzero linear terms in local coordinates. On the normalization the coordinates are functions of degree two and have simple zeros or poles there. Its punctured Euler characteristic in the convention of Corvaja–Zannier is at most four. Singularities inside the torus cause no difficulty: each hit lifts to at least one point of the normalization. The corresponding m-th power functions have nonzero differentials since p does not divide m.

Theorem 2 and Corollary 2 of Corvaja–Zannier give the number of distinct hits of μ_m² on the rescaled curve as at most

    max(3(2·m²·2·2·4)^(1/3), 12·m²·2·2/p)
    = max(A m^(2/3), 48 m²/p).

See P. Corvaja and U. Zannier, “Greatest common divisors of u−1, v−1 in positive characteristic and rational points on curves over finite fields”, Journal of the European Mathematical Society 15 (2013), 1927–1942, Theorem 2 at p. 1929 and Corollary 2 at p. 1930. https://doi.org/10.4171/JEMS/409

## Counting incidences and summing the layers

Dividing the contribution of each p by Q² gives its covered fraction ≤max(A/m^(4/3),48/p). The union of the active contributions covers the entire grid, hence at each j

    1 ≤ Σ_{p:w_p>j} max(A/q^((4/3)(w_p−j)),48/p)
      ≤ A Σ_{p:w_p>j} q^(−(4/3)(w_p−j)) + 48 Σ_{p:w_p>j} 1/p.

For any r≥1, the primes with w_p≥r belong to the two sequences 2a q^r−1 and 2a q^r+1 for positive a. The factor 2 follows since p and q are odd. In each of the two signs, the ℓ-th smallest occurring coefficient a is at least ℓ. Therefore

    Σ_{p:w_p≥r} 1/p
      ≤ Σ_{a=1}^k (1/(2a q^r−1)+1/(2a q^r+1))
      ≤ (196/195) H_k/q^r.

The last inequality uses 2a q^r≥14 and 1/(x−1)+1/(x+1)=(2/x)/(1−1/x²). At the top layer j=e−1, all active m=q; using the weaker reciprocal bound r=1 gives the two displayed consequences for q. Retaining r=e gives the sharper top incidence 1 ≤ A·#{p:w_p=e}/q^(4/3)+B H_k/q^e.

Summing the layer inequality, each of the k primes contributes a geometric series at most 1/(q^(4/3)−1) to the first term. The reciprocal term is

    Σ_p w_p/p = Σ_{r=1}^e Σ_{p:w_p≥r} 1/p
               ≤ (196/195) H_k Σ_{r=1}^e q^(−r)
               < (196/195) H_k/(q−1).

Combining the sums proves the stated conductor bound. No finiteness computation or simultaneous prime-distribution assumption enters it. The original pointwise prime-existence conjecture A154258 remains open.
