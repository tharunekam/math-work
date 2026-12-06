# Gluing unshifted moment rows by a multiplicative coset

Fix h ≥ 3, and let d be the least integer ≥2 which does not divide h. In particular d=2 for odd h. For every finite nonempty B_h set F⊂ℕ, there are arbitrarily large primes q and an unshifted finite-field moment block of size (q−1)/d which can be adjoined above F. No fresh-count marker or physical translation of the block is needed. Both integer and finite-field h-term uniqueness below allow repeated summands.

Let E be the nonzero sums of between one and h members of F, with repetition. Take primes q>h(max F+1) which split completely in the compositum of the splitting fields of X^d−s for s∈E∪{h,−1} and the d-th cyclotomic field. Discard ramified primes and primes dividing any s. Chebotarev gives positive density of these primes. Then d divides q−1 and all the indicated elements are d-th powers in F_q. For odd h one may instead take primes equal to 1 modulo 8h times the product of E, by quadratic reciprocity and Dirichlet's theorem. [Chebotarev density theorem, MIT lecture notes](https://math.mit.edu/classes/18.785/2017fa/LectureNotes28.pdf)

Let H be the subgroup of d-th powers in the multiplicative group and let C be a coset generating its cyclic quotient of order d. For each a∈C use the integer

    x(a) = Σ_{r=1}^h (hq)^{h−r} [a^r]_q,

where the representative lies between 0 and q−1. Its leading digit is nonzero and it exceeds every old site. Embed each old site in the last digit; h-term sums have no carries in base hq.

If each side of an equality contains fewer than h fresh terms, the first h−1 field power sums of the fresh parameters agree on the two sides. Pad each fresh multiset by zeros to length h−1. Newton's identities identify the padded multisets because q>h, and the nonzero fresh parameters can be distinguished from the padding. After cancellation the old sums are equal with the same number of terms, so uniqueness follows by padding with a fixed point of F. If both sides contain h fresh terms all h field moments agree, which likewise proves uniqueness.

Suppose instead that one side contains h fresh terms with parameters a₁,…,a_h and the other has r<h. Pad the latter parameter multiset to h by zeros. Elementary symmetric functions through order h−1 agree; the top elementary symmetric function on the latter side vanishes. Subtract Newton's h-th identities. The sum s of the old terms on the latter side satisfies

    s ≡ (−1)^{h+1} h ∏ a_i   (mod q).

The product is nonzero. If s is nonzero, it is in H whereas the right-hand side is in C^h, a nonidentity coset since d does not divide h. This rules out the last possible collision.

## Infinite row and the coefficient seen by this construction

Choose every new q arbitrarily large compared to the preceding endpoint and repeat. The fresh leading-place heights scale as (hq)^{h−1}q. The cosets C occupy asymptotic fraction 1/d in any fixed interval of residues rescaled to [0,1]. Indeed the indicator of C is an average of d multiplicative characters with coefficients of modulus one, and the nontrivial Gauss sums at fixed nonzero additive frequency have modulus √q; Weyl's criterion proves equidistribution. For 0<t≤1 the fresh row therefore contains (t/d+o(1))q points up to (t+o(1))h^{h−1}q^h. Its normalized counting ratio tends to t^{1−1/h}/(d h^{1−1/h}).

This formula gives the exact infinite upper limit 1/(d h^{1−1/h}) if primes at successive stages increase sufficiently fast. In the interior of a block away from its lower end, old mass divided by q tends to zero and subsequential t-limits apply. Near the lower end, the number of fresh points is at most 1+X/(hq)^{h−1}, so their normalized contribution tends to zero whenever X/q^h tends to zero while X ≥ (hq)^{h−1}. The old contribution then tends to zero since the prime can be arbitrarily large compared with the old size. Across the gap preceding each fresh block the numerator is constant and the ratio decreases from the preceding endpoint. At the new endpoint t→1, as follows from equidistribution near 1. The lower critical density is zero by making these gaps sufficiently long. These coefficients describe this particular untranslated construction. Other gluing constructions have larger upper-density coefficients. [Wang and Yang](https://arxiv.org/abs/2611.01871)

## Exact limit of the multiplicative-product restriction

If G is a finite abelian group and T⊂G satisfies 0∉hT, then |T|/|G|≤1/d. For nonempty T take K equal to the stabilizer of hT and work in the quotient of order m, where the image of T has k elements. The stabilizers of every partial sumset from T through hT are trivial in this quotient, being contained in the stabilizer of hT. Iterated Kneser gives m−1≥hk−(h−1). If k=1 and m<d, m divides h and the quotient is annihilated by h, contradicting exclusion of zero from hT (which is a whole K-coset). Thus in this case m≥d. For k≥2, d≤floor(h/2)+1: for odd h the first nondivisor is 2, and for even h≥4, h/2+1 cannot divide h since it would divide 2. Hence h≥2d−2 and h≥d. We get m≥h(k−1)+2≥dk, as first seen at k=2 and then by increasing k. In both cases |T|/|G|≤k/m≤1/d. Equality is attained by a generator coset of index d in a cyclic group. [Kneser's addition theorem](https://encyclopediaofmath.org/wiki/Kneser_theorem)

Applied to a quotient of the multiplicative group, this is the sharp density ceiling on the particular requirement that the product of h allowed phases never be the identity. The proof makes no optimality assertion for arbitrary finite-field or integer B_h rows.
