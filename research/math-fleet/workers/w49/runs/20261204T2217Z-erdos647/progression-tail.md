# A growing-prefix sieve inside progressions and a joint late-failure bound

This is a paper proof. Constants may depend on fixed parameters a, ε and s, not on the shift, residue, modulus, T or X. As in [the companion estimate](growing-window.md), 0<a<log(2)/(1+log(2)), J=⌊(log X)^a⌋ and L=log log X. Write E(X,J) for the endpoints J<n≤X passing all τ(n−i)≤i+2 for 1≤i≤J.

## Uniform progression estimate

For every fixed 0<ε≤1 there exists c>0 such that, for all large X, all integers 1≤q≤X^(1−ε) and every residue b modulo q,

    #{n ∈ E(X,J) : n ≡ b mod q} ≤ (X/q) exp(−c J L).                 (1)

There is no assumption that b and q are coprime. Take the even h and fixed weight r from the companion proof, change z to X^(ε/(4h)), and omit primes dividing q from the marked-prime sieve. The product bound from the divisor budgets is unchanged. For a product D of eligible primes we have gcd(q,D)=1. For each of the J^j choices of residue classes at the j primes there is one class modulo qD after imposing n≡b mod q. Thus, after normalizing by X/q, the CRT rounding error is bounded by (h+1)(Jz)^h/(X/q). Because J L²=o(log X), this is O(X^(−ε/2)).

Uniformly for q≤X the sum of reciprocals of the omitted primes is O(log L). Indeed, for p≤(log X)^2 use the reciprocal-prime upper bound at that cutoff; for p>(log X)^2 there are at most log X/log 2 distinct prime divisors of q, each contributing less than (log X)^(−2). Also log log z=(1−a)L+O_ε(log L). Therefore λ has the same main lower bound as before. The product, series-tail, and rounding estimates give (1) with the same positive leading logarithmic gain, decreased by a fixed margin.

## Uniform divisor moment on survivors

For every fixed integer s≥2, uniformly for integer k≥0,

    ∑_{n∈E(X,J), n>k} τ(n−k)^s ≤ X exp(−c_s J L).                   (2)

Here the shift k may itself grow with X. Put d=2^s. Let d_d(m) count ordered factorizations of m into d positive factors. Then τ(m)^s≤d_d(m). A direct injection labels d slots by subsets of {1,...,s}. For a prime of exponent e in m, an s-tuple of divisor exponents (v₁,...,v_s), with each between 0 and e, determines e subsets: at layer t=1,...,e take {j : v_j≥t}. Allocate one copy of the prime per layer to the slot for that subset, including the empty subset. The slot exponents recover every v_j by summing over slots containing j. Applying this independently at each prime proves the injection, including m=1.

In any ordered d-factorization of m≤X choose a largest factor. There are at most d choices of its position, and the product q of the remaining factors is at most m^(1−1/d)≤X^(1−1/d). For fixed ordered remaining factors and fixed sum index n, the final factor is determined by (n−k)/q and is possible only if n≡k modulo q. Thus (1), with ε=1/d, bounds (2)'s left side by

    d X exp(−c J L) ∑_{a₁···a_(d−1)≤X^(1−1/d)} 1/(a₁···a_(d−1))
    ≤ d X exp(−c J L) (1+log X)^(d−1).

The log factor is exp(O_s(L)), absorbed by reducing c since J→∞. The loss is independent of k. No independence between the divisor counts of different shifts is asserted.

## Joint count

For integers T≥1, let B(X,J,T) be the number of n∈E(X,J) for which a positive predecessor fails at some integer shift T<k<n. From (2), the union bound and the integral test,

    B(X,J,T) ≤ C_s X exp(−c_s J L) / T^(s−1).                       (3)

Indeed a failing pair contributes at least one to τ(n−k)^s/(k+2)^s; summing over k>T costs at most T^(1−s)/(s−1). This combines a growing actual divisor-budget prefix with an unconditional saving for a late failure. It gives a stronger saving under a growing-prefix condition. The [fourteen-shift argument](conditioned-tail.md) concerns a screen with its own wheel restrictions; (3) should not be applied to every integer in that different set without an inclusion argument. It is not an estimate of the *fraction* of survivors with a late failure. A lower count for endpoints passing the entire intermediate interval J<k≤T (and the initial prefix) would still be needed to infer existence. Conversely (3) does not exclude every endpoint. The formal-conjectures root remains open.
