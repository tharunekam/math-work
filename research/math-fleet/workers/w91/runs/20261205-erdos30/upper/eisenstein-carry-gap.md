# A logarithmic carry obstruction from the quotient of order three

Let A be an integer Sidon set of k marks and let D be its span. For every odd M>D, put m₀=k(k−1)/2, M₀=2m₀+1, and s=(M−M₀)/2. Let S be the positive integer differences of A. For each unordered antipodal class {d,M−d}, 1≤d≤(M−1)/2, call it doubled if both representatives belong to S, and missing if neither does. Write C,H for these classes, r=|C|, and C₀,H₀ for the numbers of doubled and missing classes with representatives divisible by 3. Divisibility is well-defined on classes whenever 3 divides M.

## Exact norm inequality

Let n₀,n₁,n₂ be the numbers of marks in the three residue classes modulo 3. Put u=n₀−n₂, v=n₁−n₂ and E=u²−uv+v². Then, whenever 3|M,

    E = k−1+s+3(C₀−H₀),
    |H|=r+s,
    r ≥ max(C₀−H₀, H₀−C₀−s).

To prove the identity, the positive differences divisible by 3 number exactly Σᵢ binom(nᵢ,2) since every unordered pair gives a different difference. There are (M/3−1)/2 antipodal classes divisible by 3. Single classes contribute one occupied value; doubled and missing classes give the indicated corrections. Expanding the squares gives

    E=k+3 Σᵢ binom(nᵢ,2)−binom(k,2).

Counting all antipodal classes in the same manner gives the second identity. The last inequality follows from 0≤C₀≤r and 0≤H₀≤r+s.

At the natural modulus M=M₀, if k=2 mod 3 and D<M₀, then

    r ≥ dist(k−1, {u²−uv+v² : u,v∈ℤ})/3.

One can strengthen this bound by restricting the norm set to values congruent to k−1 modulo 3. For example, the nearest such norms on either side of 85 are 79 and 91, forcing r≥2 when k=86. At k=1193, the adjacent values are 1183 and 1201, forcing r≥3. At k=1913 they are 1900 and 1924, forcing r≥4. These are lower bounds on cyclic defects, not constructions or record sizes of interval Sidon sets.

## Infinitely many ranks and a band of nearby moduli

There exists an absolute constant c>0 and infinitely many k=2 mod 3 such that every k-mark integer Sidon set of span D<M₀ has r≥c log k. For the same ranks the conclusion, up to a fixed absolute constant, holds simultaneously at every M=M₀+2s with 0≤s≤c log k and 3|M. Consequently the number of distinct carry pairs summed over that band is bounded below by a positive constant times (log k)².

For the proof, Dietmann, Elsholtz, Kalmynin, Konyagin and Maynard prove in Theorem 2(A) that the limsup of gap length divided by the logarithm of its left endpoint is at least (|Δ|−1)/(2|Δ|(1+log φ(|Δ|))) for the positive integers represented by any binary quadratic form of fixed fundamental discriminant Δ≠1. The value Δ=−3 is fundamental and makes this lower bound 1/[3(1+log 2)]. The norm u²−uv+v² belongs to this class, so any such gap excludes all these norms. Inside a gap with left endpoint b retain a subinterval of length c₀ log b and choose k−1≡1 mod 3 within two of its midpoint. We have k∼b and all norms are at distance at least ρ≫log k from k−1. For s≥0 the exact identity implies

    3(r+s) ≥ 3|C₀−H₀| = |E−(k−1+s)| ≥ ρ−s.

Thus r≥(ρ−4s)/3, in particular r≥ρ/6 for all 0≤s≤ρ/8 with 3|M. There are ≫ρ eligible shifts, since s runs through multiples of 3. At any one modulus each carry pair of unordered pairs of marks with sum difference M generates at most two doubled classes: the two matchings between the lower and upper pair. Every doubled class generates a carry. Here a carry is an unordered pair of unordered mark-pairs (allowing a repeated mark within either constituent pair). It cannot recur at a different positive M: the absolute difference of the two constituent sums is determined by those mark-pairs and equals M. Thus distinctness holds for the carry pairs themselves, even if their ambient modulus labels are forgotten. Different carry pairs may share marks or even the same four-element support; no distinct-support conclusion is used. This proves the stated aggregate bound. The carry classification and the identity |H|−|C|=s also appear in the existing W38 carry notes.

Published gap theorem: R. Dietmann, C. Elsholtz, A. Kalmynin, S. Konyagin and J. Maynard, *Longer gaps between values of binary quadratic forms*, International Mathematics Research Notices, DOI https://doi.org/10.1093/imrn/rnac130 .

## Elementary version

The logarithmic order of growth has an elementary proof as well. Fix an integer L≥2, x=3L and take

    P = ∏_{p≤x, p=2 mod 3} p^(⌊log_p x⌋+1).

Choose Y in [P,2P) with 3Y=−1 modulo P, possible since 3∤P. For each 1≤j≤L, the number 3j−1 is 2 modulo 3, so at least one prime p=2 modulo 3 occurs in it to odd valuation a. Here a≤⌊log_p x⌋. Therefore 3(Y+j)=3j−1 modulo p^(a+1), and the valuation of Y+j at p is exactly a. Such a number cannot be an Eisenstein norm. Indeed, p|u²−uv+v² implies p|u and p|v: if v were invertible then −u/v would be a nontrivial cubic root of unity, which is impossible in the field of p elements. Dividing through by p² repeatedly shows every such prime has even valuation in each positive norm. The interval from Y+1 to Y+L therefore contains no norm.

For a self-contained size bound, write C(n)=lcm(1,…,n). The exponents in P are at most twice those in C(x), so P divides C(x)². The quotient C(2n)/C(n) divides the central binomial coefficient (2n choose n). Indeed its p-valuation counts prime powers p^a in (n,2n], each of which contributes 1 to the corresponding term in the factorial valuation of that binomial coefficient; the remaining terms are nonnegative. Thus C(2n)≤4^n C(n), giving C(2^h)≤4^(2^h−1). Taking the first power of two ≥x shows C(x)≤4^(2x). Hence log P≤12L log 4. Also P≥2^(⌊log₂ x⌋+1)>x. A k−1 congruent to 1 modulo 3 nearest the midpoint of [Y+1,Y+L] has distance at least L/2−2 from every norm, k≤3P, and k→∞. This proves the same logarithmic obstruction for the natural modulus and the same positive-width band, without the published theorem. The published estimate improves the explicit asymptotic coefficient.

There is an equivalent shorter construction that only uses least common multiples. Let D be the least common multiple of 2,5,…,3L−1. None of its prime divisors is 3, so D² is 1 modulo 3. Put Y=(D²−1)/3. For each j, writing n=3j−1 gives exactly

    3(Y+j) = D²+n = n[1+n(D/n)²].

The bracket is 1 modulo n. Every prime dividing n therefore has the same valuation in 3(Y+j) as in n, and the chosen inert prime divides neither 3 nor the bracket. This again excludes each Y+j. Here D divides C(3L), and D≥3L−1, so Y grows and log Y≤12L log 4 by the same argument. This choice needs no modular inverse or logarithms in its construction.

## A statement for arbitrary cyclic sets

For any k-point subset of ℤ/M₀ℤ with 3|M₀, let R(d) be the number of ordered pairs of different marks with difference d≠0. Put U=Σ_{d≠0}|R(d)−1|. Total surplus equals total deficit. The integer

    J=(1/2) Σ_{d≠0, 3|d} (R(d)−1)

is integral by antipodal symmetry. Its absolute value is at most U/4. Counting ordered equal-residue pairs gives E=k−1+3J, so U≥(4/3)dist(k−1,norms). For a Sidon interval ruler embedded into this cycle, R(d)∈{0,1,2} and U=4r. In particular, along k≡2 mod 3 the limsup of the minimum of U/(4 log k) over all k-element cyclic sets is at least 1/[18(1+log 2)], by Theorem 2(A) and the midpoint construction. This minimum is over a nonempty family for every k. The interval Sidon result is a dichotomy for every k-mark Sidon ruler: either its span is at least M₀ or its cyclic multiplicity defect obeys the stated lower bound on the selected ranks.

This obstruction constrains near-perfect cyclic embeddings, including a band of moduli. It does not supply an upper bound on r in terms of the span, so it does not settle either the all-N upper estimate or the full Erdős 30 problem. No global priority claim is made for the norm identity or its robust application.

The zero-defect order-three intersection-number condition for difference sets appears in §III of Ding, Tan and Tan, *Six Constructions of Difference Families*. Buratti and Stinson treat square obstructions at even moduli in §3 of *New Results on Modular Golomb Rulers*. The estimates above quantify difference multiplicity defect and distinct carries across a band of odd moduli. [Ding, Tan and Tan](https://arxiv.org/abs/1411.3643) · [Buratti and Stinson](https://arxiv.org/abs/2007.01908)
