# Exact subfield-output counts for every power with a Frobenius restriction to the unit circle

Let q=2^m, K=GF(q), L=GF(q²), and N(x)=x^(q+1). Suppose that d≡2^j modulo q+1. Write s=2^j and d≡s+h(q+1) modulo q²−1. With F(0)=0 we have F(x)=x^s N(x)^h away from zero. The parameter h is read modulo q−1 and may have either sign. Put g=gcd(h,q−1)=gcd(d−s,q−1).

Exactly (g+1)q original inputs x have F(x+1)+F(x) in K. Exactly gq of these inputs lie outside K, and every output for those gq inputs is a nonzero h-th power in K. In particular
```
Δ(F) ≥ 2 ceil(g² q / (2(q−1))) ≥ g²+1.
```
If g>1, the full-field uniformity is at least ten. This applies to every index j and every field size. It also applies to negative-dyadic unit-circle exponents by replacing j with j+m.

## The complete pointwise formula

In fact let H be any function K*→K, and define F(x)=x^s H(N(x)) for x≠0, F(0)=0. Write δ_K(y) for the derivative count of its restriction to K at increment one and let Tr be the binary absolute trace of K. For y∈K,
```
δ_L(y) = δ_K(y) + 2 · #{(n,n')∈(K*)² :
    H(n)=H(n')=y,   t=n+n'+1≠0,   Tr(n/t²)=1 }.
```
Indeed, write t=x+x^q, n=N(x), n'=N(x+1)=n+t+1. Outside K, t≠0, and the conjugate sum of the derivative is t^s(H(n)+H(n')). The derivative lies in K exactly when H(n)=H(n'), in which case it equals H(n). Fixing t,n gives two points outside K precisely when X²+tX+n is irreducible over K, equivalently Tr(n/t²)=1. This proves the formula with ordered n,n'. It does not assume that H is a permutation.

In particular, when h is a unit modulo q−1, the sole non-ground inputs giving a ground-field output lie on x+x^q=1. For nonzero ground y the excess count is exactly 2 Tr(y^(1/h)), where 1/h is the inverse residue modulo q−1; the excess at y=0 is zero. The restriction to K has exponent s+2h, with zero handled by F(0)=0 as usual. This gives the complete counts at q target values in the original full field from a single ground-field derivative.

## Counting by the norm ratio

Take H(n)=n^h. The common-value condition is n'=ρn with ρ in the g-element subgroup of h-th roots of unity of K*. If ρ=1, t=1, and precisely q/2 choices of n satisfy Tr(n)=1. If ρ≠1, then t=1+(1+ρ)n. Changing variables u=1/t bijects the permitted n before imposing the trace test with K minus {0,1}. Set a=(1+ρ)^(−1). Then
```
Tr(n/t²)=Tr(a(u²+u))=Tr((a+√a)u).
```
Here a is neither 0 nor 1, so a+√a≠0. The nonzero trace functional has exactly q/2 inputs of trace value one. Both excluded u=0,1 give zero because Tr(a)=Tr(√a). Thus every ρ contributes exactly 2(q/2)=q original inputs outside K. Summing yields gq. Every x∈K also returns a ground output. The gq outside inputs occupy only the (q−1)/g nonzero h-th powers. Their largest fibre is even and at least their average g²q/(q−1)>g². This proves the differential bound; it needs no coprimality of d modulo q²−1.

## All negative antipodal cubics in even half-degree

For every even m, no exponent −(q+1+2^j) is a four-uniform permutation. At even j its absolute value is divisible by three, as is q²−1. At odd j use the congruence
```
−(q+1+2^j) ≡ 2^(j+m) − (2^j+1)(q+1)   modulo q²−1.
```
Here g=gcd(2^j+1,q−1) is divisible by three, so the original differential uniformity is at least ten. For arbitrary parity with g>1 the same quantitative lower bound applies.

## Counting exponent orbits removed before derivative search

The multiplicative order of two modulo q+1 is 2m, as 2^m≡−1 and no power with exponent between 0 and 2m is congruent to one. For 0<k<m this follows from 1<2^k<q+1; for m≤k<2m use 2^k≡−2^(k−m). Therefore each Frobenius orbit restricting to a Frobenius on the unit circle has a unique representative with torus residue one. Its ground exponent a is arbitrary modulo q−1, and it is a permutation precisely for gcd(a,q−1)=1. In that normalization g=gcd(a−1,q−1). Among the φ(q−1) permutation orbits in this unit-circle family, at most
```
∏_{p^e || q−1} p^(e−1)(p−2)
```
can have differential uniformity four. The exact number in a given g-class factors over p^e: if v_p(g)=0 the local factor is p^(e−1)(p−2); if 0<i=v_p(g)<e it is p^(e−i−1)(p−1); if i=e it is one. These counts use only the Chinese remainder theorem and the exclusion of residues zero and one modulo each prime.

Along m=t! the proportion surviving this single necessary condition tends to zero. Every odd prime p≤t+1 divides 2^m−1, and the upper bound on the surviving proportion is the product of 1−1/(p−1) over its prime divisors. The divergence of the sum of the reciprocals of primes gives the limit. This density statement concerns the designated Frobenius-unit-circle family.

## Verification

The independent native test constructs every binary quadratic tower with m=2,…,8 using explicit base arithmetic and an irreducible quadratic, computes the original F(x+1)+F(x) at every input for every h modulo q−1 and every Frobenius index modulo 2m, and compares every ground target with the ordered-pair formula, the total mass and the bound. The resulting 7,098 parameter pairs cover 299,965,248 direct derivative evaluations and 1,332,672 target-count comparisons. Build with `g++ -O3 -std=c++17 check.cpp -o check` and run `./check`. The universal claims have the proofs above.
