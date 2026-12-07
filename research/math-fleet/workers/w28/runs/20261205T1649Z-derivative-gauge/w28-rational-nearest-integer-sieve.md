# Exactly which small divisors the true rational endpoint has already sieved

Fix a reduced rational x=a/b in (0,1) and an actual squarefree parent A with R_A=φ(A)/A>x. Put g=gcd(A,φ(A)), c=φ(A)/g, d=A/g, k=bc−ad>0. Then Q_A=bc/k=1+ad/k. Define n=floor(Q_A)+1, require n>P⁺(A), set f=nk−bc. The complete 0<n−Q_A≤1 endpoint is represented, including the case Q_A is integral:

    1≤f≤k,       b c=nk−f,       a d=(n−1)k−f,
    n−Q_A=f/k,   b An [R_A(1−1/n)−x]=g f.                          (1)

Thus for bounded true terminal defect the apparent singular factor is exactly b/(g f) in 1/e; no approximation to 1/δ is necessary. Rationality is essential in this note. The candidate ordinate coincides with the actual totient ordinate of An whenever n is prime. For each fixed triple (k,f,n) the equations give at most one squarefree A, because they determine c/d, and different squarefree supports have different Euler ratios by cancelling their intersection and using their largest differing prime.

Let h=gcd(k,f)=gcd(bc,ad); it divides ab, since gcd(a,b)=gcd(c,d)=1. Write u=k/h, v=f/h, B=bc/h, D=ad/h. Then B=nu−v, D=(n−1)u−v, and gcd(B,D)=gcd(B,u)=gcd(D,u)=1. Consequently

    gcd(n,B)=gcd(v,B),              gcd(n,D)=gcd(u+v,D).             (2)

Every prime factor of B or D is smaller than n, for n>max(a,b,P⁺(A)): c divides φ(A) and d divides A. Thus either nontrivial gcd in (2) certifies a composite candidate before primality testing. When both equal one, n automatically passes every sieve prime dividing BD, even for a composite n. No information about small divisors outside BD has been gained from this test.

For a concrete actual parent take x=3/4 and A=5·17·257·65537=(2³²−1)/3. Then φ(A)=2³⁰, g=k=f=1, Q_A=2³², and the nearest strictly larger integer is 2³²+1=641·6700417. All A and φ(A) factors are coprime to this candidate and every sieve through 640 accepts it. The preceding true labels A=5, 5·17, 5·17·257 have the prime candidates 17,257,65537. This example uses δ=1 exactly and asserts no infinite Fermat-prime family.

## The affine cyclic restriction already forces singular Fourier energy

The reduced denominator d is squarefree and cyclic, meaning gcd(d,φ(d))=1: any prime of d divides A and does not divide φ(A), while φ(d)|φ(A). Hence if a prime ℓ divides d, every distinct prime r≡1 modulo ℓ is forbidden from dividing d. For fixed k,f, exclude the finite set of primes dividing 2ak(k+f). At every other prime ℓ, the condition ℓ|d is exactly

    n ≡ (k+f)/k  modulo ℓ,                                           (3)

a nonzero residue. Define a closed subset C of the profinite integers by forbidding every pair of simultaneous residues (3) at such ℓ and r with r≡1 modulo ℓ. Every candidate n with the given k,f lies in C, regardless of primality.

The sieve uses only odd primes. Even after forgetting the entire two-adic coordinate, C has measure zero for both Haar probability on the odd profinite integers and Haar probability on the odd profinite units. In particular it is null for the corresponding full profinite reference measures. Under the first reference measure the independent coordinates in (3) have event probabilities 1/ℓ; under the second they have probabilities 1/(ℓ−1). Almost surely at least one nonexceptional ℓ has its specified residue, because the sum of these probabilities diverges. For each fixed such ℓ the probability that no eligible r≡1 modulo ℓ has its specified residue is zero by the divergence of the reciprocals of the primes in that fixed reduced progression and the independence of the coordinates. A countable union over ℓ gives the conclusion. Thus bounded Fourier energy at every level cannot hold for any nonzero limiting mass of unfiltered candidates in a fixed finite collection of reduced-defect pairs. The affine cyclic obstruction already gives singularity before the unknown primality bias. Mass on the units themselves is a separate requirement.

## An actual little-o improvement to the large-cancellation tail

Suppose x is not attained by any squarefree Euler product and k,f are fixed. For dyadic P and P≤n<2P, the number of possible integer candidates is o_{a,b,k,f}(P/log P); the number of possible prime candidates is o_{a,b,k,f}(P/log²P). Both bounds count all squarefree A, including arbitrarily large cancellation g, by the uniqueness above.

Indeed R_A−x=k/(bd) is comparable to 1/P by (1). The established Nielsen rank bound gives 2^ω(A)≫_{a,b}log P for these actual ratios (sharp-rational-gap.md). Since g is squarefree, 2^(ω(A)−2) divides c. In particular one common power 2^m comparable to log P divides all c in this dyad. Thus k n≡f modulo 2^m restricts n to at most one class modulo M_P=2^m/gcd(k,2^m), with M_P comparable to log P for fixed k. If the congruence is insoluble there are no entries. A nonunit class modulo M_P has no primes for large P.

For a fixed odd modulus made of the finite sieve primes, the residue distributions in this class tend uniformly to the uniform local integer distribution for integer n, and the uniform local unit distribution for prime n in a unit class. For integers this is direct counting modulo the product. For primes apply the Siegel–Walfisz prime number theorem uniformly for modulus M_P times the fixed modulus, which is O(log P) with the latter constant fixed. The original integer class has O(P/log P) members, and the prime class O(P/log²P). The closed-set calculation above can be exhausted by finitely many forbidden pairs for which the surviving conditional proportion is arbitrarily small. Letting this proportion tend to zero proves both little-o estimates. No moving odd sieve modulus is required.

On the same family T_An is comparable to P², δ=f/k, and A=g d is comparable to gP. Therefore, for 1≤G≤P^C with fixed C, the genuine potential from g≥G is

    Σ_{A,n prime,g≥G} U_An = o_{a,b,k,f,C}( P/[G log⁴P] ).

Indeed U_An ≪ [1+log g/log P]/[g log²P] and this bound decreases in g for large P. All integer candidates satisfy the companion o(P/[G log³P]) for their synthetic U. At G comparable to P/log³P the prime bound is o(1/log P), excluding a positive logarithmic share at the equality threshold of the earlier two-adic estimate. These assertions also hold over any fixed finite list of k,f. They do not give the o(log P) count needed for bounded g and bounded k,f. In that difficult range the remaining exact problem is the weighted prime count on the affine cyclic set (3), after removing the forced prime divisors in (2); estimates treating all residue coordinates as uniform would contradict (3).

The analytic progression estimate used for the varying power of two is the classical Siegel–Walfisz theorem. [Statement in Theorem 1.7.3](https://opus.uleth.ca/bitstream/handle/10133/4463/LUMLEY_ALLYSA_MSC_2014.pdf?sequence=3#page=37)
