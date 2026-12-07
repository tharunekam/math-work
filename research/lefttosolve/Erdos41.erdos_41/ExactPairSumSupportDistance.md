# Exact edit distance of finite ordinary B₃ pair-sum supports

If A≠B are ordinary B₃ sets of N integers each, with N≥8, then

    |(A+A) △ (B+B)| ≥ 2N−2.

This minimum is attained for every N≥8. All pairs attaining it differ by a single site replacement. Thus the complete unmarked pair-sum support corrects N−2 arbitrary changes to its binary entries by nearest-neighbor decoding among N-site ordinary B₃ inputs. At N−1 errors a received binary set can lie equally close to two different inputs. The edit distance counts both additions and deletions. It does not quotient out translations or reflections.

Write S=A+A, V=B+B and ℓ=|S∖V|=|V∖S|. Both sumsets have size binom(N+1,2). For a∈A define e_a=|(a+A)∖V|. Each lost pair sum occurs in at most two such stars since A is Sidon, so Σ e_a≤2ℓ.

## Two surviving stars align the original sites

Take two distinct sites a<b with the two smallest deficiencies. Put η=e_a+e_b, so η≤floor(4ℓ/N). At least N−η sites x∈A have both a+x and b+x in V. If this number is greater than floor((2N+1)/3), the sharp nonnative autocorrelation bound of SharpUnsignedPairCodegree.md implies that b−a is a positive native difference of B. Let v−u=b−a be its unique representation in B. The exact native unsigned slice gives a+x∈u+B, hence x+(a−u)∈B for every surviving x.

This alignment is a single translation with a determined orientation. If t=a−u≠0 and C is the aligned set of surviving x, then 2t+(C+C)⊂V. Its overlap with S has at most N sites because C+C⊂S and the autocorrelation of S at the nonzero shift 2t is at most N. It follows that ℓ≥binom(|C|+1,2)−N. Therefore whenever

    N−η > floor((2N+1)/3) and binom(N−η+1,2)−N > ℓ,

the alignment is literal: |A∖B|≤η. This gives a quantitative inverse theorem even when ℓ is a small fixed fraction of N², with no unknown translation in the conclusion.

For ℓ≤N−1 one in fact has η≤2. If the two smallest deficiencies summed to at least three, their possibilities would force the total to be at least 2N−1: a smallest deficiency 1 forces all the others to be at least 2, a smallest deficiency 0 forces the others to be at least 3, and if all are ≥2 the total is ≥2N. This contradicts 2ℓ≤2N−2. Now N−2>floor((2N+1)/3) and binom(N−1,2)−N>N−1 for N≥8. Hence A and B already share at least N−2 actual sites.

## Exact losses after alignment

Let C=A∩B and k=|A∖B|. For every a∈A∖B, at most one x∈C has a+x∈V. Writing a+x=r+s with r,s∈B gives a=r+s−x, whose negative site x is different from both r and s since a∉B. Two such representations must have the same negative site by B₃ cancellation in B. The sums a+x across the missing sites and common sites are all distinct by Sidon uniqueness in A. Including the fact that C+C is preserved gives

    k(N−k−1) ≤ ℓ ≤ kN−binom(k,2).

In particular k=2 costs at least 2(N−3)>N−1 for N≥8. Thus if A≠B and ℓ≤N−1 there is exactly one replacement.

Write A=C∪{a}, B=C∪{b}, interchanging their names if necessary so d=b−a>0. There are exactly N sums outside C+C in each row. A preserved such sum must come from one of the following three types:

1. a+x=b+y with x,y∈C, or x−y=d. There is at most one by Sidon uniqueness in C.
2. a+x=2b for x=b+d∈C.
3. 2a=b+y for y=a−d∈C.

The first type cannot coexist with the second, which realizes the same old difference d by a distinct pair in B. Nor can it coexist with the third, by the same argument in A. If the second and third both occurred then A would contain a−d,a,a+2d, contradicting 3a=2(a−d)+(a+2d) and ordinary B₃. Consequently at most one sum outside C+C is shared, so ℓ≥N−1. This proves the minimum lower bound and identifies the equality cases as the one-replacement examples with one of the three coincidences.

For sharpness take any (N−1)-site ordinary B₃ set C⊂ℕ, choose x<y∈C, and take a>3max C and b=a+y−x. Both append operations preserve B₃, by separation according to the multiplicity of the new site in each triple. Exactly one extra sum survives, namely a+y=b+x. Therefore ℓ=N−1. Taking the intersection of these two sumset supports as received data produces the decoding ambiguity at N−1 changes.

The native companion checkers/verify_unsigned_sumset_distance.mjs checks sharp constructions separately for every N from 8 through 20 and tests 117 additional pairs, including two-site replacements, literal translations and reflections. It recomputes B₃, all sum supports, the missing star degrees and the recovery step. No assertion about the still open infinite counting liminf is needed for this finite code distance.
