# Distinct exceptional inputs for every power width below the square root

Let the width of the A154258 least-prime-factor sieve be λ n^γ, for fixed λ>0 and 0<γ<1/2. Let M(X) count distinct inputs 5≤n≤X with at least one surviving odd composite residual, and M*(X) the distinct inputs with at least one surviving nonsquare. Let I(X) count distinct composite residuals at each input, summed over inputs. Shifts are counted by their integer values throughout.

* For 0<γ<1/2 both M*(X) and M(X) have order X^(1/2+γ).
* For 1/15<γ<1/2 both have the same asymptotic as I(X), namely 2λB(1+2γ) X^(1/2+γ), with B=4/[9(log φ)²].
* Throughout the first range, all but a vanishing fraction of surviving incidences occur at inputs admitting exactly one surviving composite residual. More precisely the excess I(X)−M(X) is O_ε(X^(max(1/2,2γ)+ε)) for each ε>0.

These are analytic results about composite false positives in the sieve. Whether every relevant n has a prime residual remains open. The incidence estimates used here are in [POWER-WIDTH.md](POWER-WIDTH.md) and [LOGARITHMIC-GAPS.md](LOGARITHMIC-GAPS.md).

## Counting collisions

Work on X≤n<2X and write Y=√X, D=Y^(2γ). Implied constants may depend on λ,γ. A composite survivor is pq, with primes p≤q, where p≥√n−O(D), p∼Y in the sense p≍Y, and p³>2X for sufficiently large X. Thus q−p=O(D) and h=n−pq=O(YD). Both primes are odd. Set k=(p+q)/2 and v=(q−p)/2. Then k≍Y, 0≤v≤CD, and n=k²−v²+h. The union of possible distinct shift values on the interval has cardinality O(log²Y) by the Fibonacci shift count.

Consider two different incidences for the same input. They have h≠h′, since n and h determine pq and unique prime factorization recovers the ordered pair p≤q. Define E=k′²−k²+h′−h. Equality of the inputs gives

    (v′−v)(v′+v) = E.

Fix h,h′ and k. Since |E|≤C²D², all eligible values of k′² lie in an interval of length O(D²) centered at k²+h−h′. The eligible integer squares have gaps ≫Y, so there are O(1+D²/Y) choices of k′. This spacing argument places no restriction on whether h exceeds Y.

If E is nonzero, either sign is allowed. Factoring |E| shows that the number of pairs v,v′≥0 is at most 2τ(|E|). This also covers a zero half-gap. The divisor bound τ(m)≪_ε m^ε then gives at most (Y+D²)Y^ε collisions of this type after summing over shift pairs and O(Y) values of k, with ε arbitrarily small.

If E=0 then v=v′ and

    (k′−k)(k′+k)=h−h′≠0.

For each shift pair, factor the nonzero right side to obtain at most 2τ(|h−h′|) ordered pairs k,k′. At most O(D+1) equal half-gaps remain. Summing over shift pairs contributes at most O_ε((1+D)Y^ε). This case matters even when h and h′ are small compared with the input. Both branches of the count include actual finite examples in the accompanying enumeration.

Thus the number of ordered pairs of different surviving incidences at one input is O_ε((Y+D²)Y^ε). Since D=Y^α with α=2γ strictly between zero and one, this is o(YD). At an input of multiplicity m≥2, both m and 2(m−1) are at most m(m−1). Consequently both the count of nonunique incidences and twice the excess of incidences over occupied inputs are bounded by the ordered-pair count.

## Passing from incidences to inputs

Dyadic summation gives the stated global error for I(X)−M(X). The preceding two-prime sieve upper bound and prime-bin occupancy lower bound already give order DY for nonsquare incidences on each dyadic interval for every fixed α∈(0,1). Subtracting o(DY) gives the same order of magnitude for distinct inputs, including γ≥1/4. For γ>1/15 the previously established incidence asymptotic and its coefficient survive this subtraction. All square incidences together are O(√X log X), hence deleting squares also leaves the same leading constant. This proof gives no claim at γ=0 or γ=1/2.

The elementary divisor bound is proved, for example, in Terence Tao, [The divisor bound](https://terrytao.wordpress.com/2008/09/23/the-divisor-bound/). The short-interval prime number theorem used for the exact coefficient is due to Guth and Maynard and is cited in POWER-WIDTH.md. The collision argument was independently reviewed for the signs, the equal-gap case, shift-value multiplicity, dyadic endpoints and factor ordering.
