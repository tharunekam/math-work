# The largest primes below a represented integer

Let a class a modulo Q be supported if some s₀,t₀≥2 give an eligible shift h₀=F(s₀)+F(t₀)² with gcd(a−h₀,Q)=1. Eligibility means F(s₀) or F(t₀) is odd.

**Theorem.** Fix a supported class, m≥1, a nonnegative integer D, and a real θ with 7/12<θ≤1. There are a finite set of eligible index pairs and a bound H, independent of X, such that every sufficiently large [X,X+X^θ] contains at least c X^θ/(log X)^k integers n≡a mod Q with these properties:

1. Each of the m largest primes at most n gives a witness to the original A154258 statement at n, using an index pair from the fixed finite set. Each of these primes lies in [n−H,n].
2. The interval [n,n+D] consists of composite integers.
3. One may hold the ordinary index equal to s₀ throughout, hold the squared index equal to t₀ throughout, or make the ordinary and squared indices each pairwise distinct, with the two sets of indices disjoint. One may prescribe congruence classes s≡s₀ and t≡t₀ modulo any fixed positive integer and an arbitrarily large lower bound for every varying index.

The constants may depend on all the fixed parameters. A finite pigeonhole argument gives a single list of m ordered witnesses realizing the m largest primes for infinitely many n. An unsupported class has the reverse property: for each n in that class every prime witness divides Q. Once the largest prime below n exceeds Q it cannot be such a witness. Thus a single local coprimality test characterizes the progression classes with this recurring largest-prime property for every m.

## Composite offsets and admissible linear forms

Take k large enough for m in Maynard's short-interval theorem. Let P be the product of primes at most k. For Q odd, first lift a to a residue modulo 2Q whose difference with h₀ is odd. For Q even use a as given. Call the resulting modulus q and the chosen representative a₀. Put B=lcm(q,P). The Fibonacci pair update (u,v)↦(v,u+v) is invertible over the finite set of pairs modulo B. Its orbit through (0,1) has a positive period T. Multiply T by any prescribed index modulus. Along either index progression based at s₀ or t₀, Fibonacci values keep their residues modulo B. This preserves eligibility, because B is even.

Choose k index pairs as stipulated, giving distinct shifts h₁,…,hₖ congruent to h₀ modulo B. In the two-varying case choose each subsequent pair above all indices used earlier, and choose different indices within the pair. The shifts increase strictly because Fibonacci numbers increase strictly from index 2 onward. In the fixed-coordinate cases increase only the other index. We may take every hᵢ>0. Write H=max hᵢ.

For each integer e between −D and H other than the k selected shifts, choose a different auxiliary prime rₑ>max(q,H+D,k). Impose n≡e mod rₑ and n≡a₀ mod q. The Chinese remainder theorem gives a progression n=Gz+b. Increase b by a multiple of G until b>H. For all sufficiently large n on this progression, n−e is a proper positive multiple of rₑ. Every prime in [n−H,n+D] must therefore equal n−hᵢ for some i.

The k linear forms Gz+b−hᵢ are admissible. If ℓ divides q, all their values are units modulo ℓ by the seed. If ℓ=rₑ, then e−hᵢ is nonzero modulo ℓ, since 0<|e−hᵢ|≤H+D. If ℓ does not divide G and ℓ≤k, all hᵢ coincide modulo ℓ, so only one root class is forbidden. For ℓ>k outside G, the k forms exclude at most k classes. Their positive slopes coincide and their intercepts are distinct, so they are pairwise nonproportional.

Maynard's Theorem 3.4 now yields at least c′Y/(log Z)^k parameters z in each sufficiently large [Z,Z+Y], for Z^(7/12+ε)≤Y≤Z, for which at least m of these forms are primes. Choose 0<ε<θ−7/12 and apply this to a subinterval in parameter space of length comparable with X^θ/G, starting at Z comparable with X/G; shrinking by a fixed factor handles θ=1 and endpoints. All prime values tend to infinity. No other primes intervene from n−H through n+D. Sorting the prime values proves both claims about the top primes and the composite interval. For a purely qualitative proof the corresponding Maynard–Tao infinitude theorem suffices. This argument applies the published prime-cluster theorem; the analytic sieve has not been formalized here.

## Several targets with the very same predecessor primes

Fix any finite nonempty set S of ordinary indices at least 2. Let L=max{F(s): s∈S}. Fix m and θ as above. In every sufficiently large [X,X+X^θ] there are ≫ X^θ/(log X)^k integers y for which all integers y+F(s), s∈S, have the same m largest primes. For each of those primes p there is a single squared index t(p)≥2, with F(t(p)) odd, such that **simultaneously for all s∈S**

    y+F(s) = p+F(s)+F(t(p))².

To see this, use the composite-offset construction with shifts hᵢ=F(tᵢ)² alone, starting with t₀=2, even y, and D=L. The proof only uses distinct congruent shifts and a coprime seed; 2−F(2)² is odd. The top primes for y are then the top primes for every y+F(s). In particular the three consecutive integers y+1,y+2,y+3 share all these witnesses, using indices 2,3,4. The indices t(p) can be required to exceed any prescribed bound. Finite sets of squared offsets have the transposed conclusion by starting with odd ordinary Fibonacci values instead. This establishes simultaneous representations for arbitrarily many prescribed Fibonacci translates.

For example y=11,528 gives this conclusion for the six offsets 1,2,3,5,8,13 and the three primes 11,527, 11,519, 11,503. Their deficits below y are respectively 1,9,25, the squares of F(2), F(4), F(5). The only primes in [11,503,11,541] are precisely those three. The adjacent executable checks the interval by sieving.

James Maynard, *Dense clusters of primes in subsets*, Compositio Mathematica 152 (2016), Theorem 3.4. https://doi.org/10.1112/S0010437X16007296

W. D. Banks, T. Freiberg, C. L. Turnage-Butterbaugh, *Consecutive primes in tuples*, Acta Arithmetica 167 (2015), pp. 261–266, Maynard–Tao formulation and Theorem 1. https://doi.org/10.4064/aa167-3-4
