# Universal affine symmetrization of B_h sets and the symmetric version of Erdős 41

For h≥2 let P(h) have the meaning of Ciccone and Gonçalves: every length-h sum on a set of integers has a unique reduced signed multiset, after repeatedly erasing opposite pairs u,−u. A pair 0,0 may also be erased if zero is present. Each length-h representation of a label is the same reduced multiset together with the required number of opposite pairs. [Definition 2 and the examples in *Sharp Fourier Extension on the Circle Under Arithmetic Constraints*](https://arxiv.org/pdf/2208.09441).

Let m≥1 and r be integers, with m positive, and write T(a)=ma+r. The following statements include all finite and infinite B_h sets of natural numbers on which T is strictly positive.

1. The symmetric set S=±T(A) satisfies P(h) for every such A **if and only if** m/gcd(m,2r)≥h.
2. The symmetric set S₀={0}∪±T(A) satisfies P(h) for every such A **if and only if** m/gcd(m,r)≥2h−1.
3. For each fixed transform satisfying the indicated criterion, P(h) of that transform of A is actually equivalent to B_h of A. For necessity in this last assertion, any two unequal ordinary h-multisets of original values retain their difference as positive signed cores.

Thus the smallest possible universal positive dilation without zero is h for odd h and h+1 for even h, using r=1 in each case. With zero the smallest is 2h−1. In particular a positive B₃ row gives the symmetric P(3) spectra ±(3A+1) and {0}∪±(5A+1); neither universal scale can be lowered under its respective convention.

## Proof without zero

In a length-h representation using p positive terms, the sum is congruent to r(2p−h) modulo m. Equality of two such representations forces m/gcd(m,2r) to divide p−p'. The possible difference has magnitude at most h. When the effective modulus is at least h, the only possible nonzero difference is ±h; that would compare a strictly positive all-positive sum with a strictly negative all-negative one. Hence p=p'.

Write P,N for the multisets of original terms entering positively and negatively and P',N' for the other representation. Moving terms to opposite sides gives equal sums of T on P⊎N' and P'⊎N. Each multiset has size h, so the constants r cancel, and then the common dilation cancels. The B_h property says that P⊎N'=P'⊎N. Thus each original value has the same signed multiplicity on both sides. Cancelling opposite copies leaves precisely these signed multiplicities, proving P(h).

If q=m/gcd(m,2r)<h, choose u=T(a)>0, large enough that v=(2q+1)u=T(b) for another natural b. This lies in the required affine class since m divides 2qr. The two-site A={a,b} is B_h for every h: the sum determines the number of copies of b. On the symmetric set there are nevertheless unequal reduced signed cores in

    (q+1) copies of (−u) = q copies of u together with (−v).

Both lengths are q+1≤h. Pad each side with the same h−q−1 copies of u; differing signed multiplicity profiles cannot become equal through common padding. This proves sharpness.

## Proof with zero

Let a representation have p positive and n negative terms and fill the remaining positions by 0. Its residue is rD, where D=p−n is between −h and h. Equality of two representations implies q=m/gcd(m,r) divides D−D'. If q≥2h−1, a nonzero difference can only have absolute value 2h−1 or 2h. At one extreme D=h or h−1, all nonzero terms are positive; at the other D'=−h or −h+1, all nonzero terms are negative. Since h≥2, neither sum is zero. Equality is impossible. Consequently D=D'.

Transporting negatives across gives multisets of equal length k=p+n'=p'+n. Their combined length 2k is at most 2h, so k≤h. As above their sums in original A are equal. B_h implies uniqueness for all equal shorter lengths by padding both lists with the same fixed site of A, with the empty A immediate. Therefore the signed nonzero multiplicity profiles agree. After deleting all nonzero opposite pairs, the surviving number of zeros modulo 2 is the parity of h minus the common number of nonzero core terms. All other zeros can be removed in pairs. This supplies precisely the unique reduced P(h) core.

Conversely let q=m/gcd(m,r)≤2h−2 and take u=T(a)>0 large with v=(q+1)u=T(b). Choose L=min(h,q+1); then 0≤q+1−L≤h−1. Compare L copies of u with one copy of v and q+1−L copies of −u, padding each side with zeros to length h. Their sums agree but one signed core contains v and the other does not. Again the two input sites form a B_h set.

## Growth, the root question, and circle spectra

For any positive row A the displayed construction has

    |±(mA+r)∩[−X,X]| = 2 A((X−r)/m)

at large X, with one more site when zero is adjoined. Conversely the positive half of a symmetric P(h) set is B_h, since positive tuples have no opposite pairs. Consequently there is a positive B₃ row of nonvanishing lower cubic counting density if and only if there is a symmetric P(3) spectrum of nonvanishing lower cubic counting density, with or without requiring the spectrum to contain zero. The same equivalence holds for the optimal counting exponent at every h.

Cilleruelo and Tesoro produced a positive B₃ sequence with counting exponent √5−2 and a positive B₄ sequence with exponent √10−3. The affine transforms therefore give **symmetric** P(3) and P(4) spectra with those exponents, including spectra containing zero. Ciccone and Gonçalves give symmetric greedy examples with exponent 1/(2h−1), discuss faster positive examples, and show that an unshifted union A∪(−A) can fail the P(h) property. The affine construction applies directly to their stated definition. [Cilleruelo and Tesoro, *Dense infinite B_h sequences*](https://arxiv.org/abs/1206.3087) and [Ciccone and Gonçalves, Sections 1–2](https://arxiv.org/abs/2208.09441).

For the [bounded signed ambiguity tower](NestedSignedMultiplicityTower.md), ±(3B_g+1) has at most g uncancelled triples at any label. Modulo 3 the sign split is unique apart from oppositely signed pure sums, which cannot have the same value; a nontrivial mixed-sign label equal to a site would contradict the Sidon property. Thus labels lying in that symmetric spectrum have only the expected cancelling representations. This gives a nested symmetric counterpart at exact growth exponents g/(3g+2), with full P(3) at its first level.
