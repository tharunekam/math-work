# Every minimum-period least-lcm pair tree fails for nine signed rows

Consider the least-common-multiple binary construction on leaves 1 through 9. At a vertex with child weights a and b let L=lcm(a,b), attach independent normalized sign polynomials of lengths L/a at weight a and L/b at weight b, and return weight 2L. The product P of all these finite polynomials has degree K−45, where K is the root weight. Flatness of P gives a nine-row infinite solution by the exact pair lifting identity. This note proves that every such P with the minimum K=10,080 has some coefficient of absolute value at least two by degree 5,043, allowing all block signs to vary independently. The remaining root weights of this construction, and the original unrestricted problem, are outside this exclusion.

## Direct certificate for one family

For block i write its weight w_i and length l_i. Let U_i=1+X^{w_i}+⋯+X^{(l_i−1)w_i}, U=∏U_i, and C_i=∏_{j≠i}U_j. A normalized signing of block i subtracts 2∑_{j=1}^{l_i−1} b_{ij}X^{jw_i} from U_i, with b_{ij}∈{0,1}. Thus

    P ≡ U − 2∑_{i,j} b_{ij} X^{jw_i} C_i   (mod 4).

A certificate is a finite set S of degrees. The independent checker verifies all three assertions:

1. [X^d]U is even for every d∈S.
2. ∑_{d∈S}[X^d]U ≡ 2 (mod 4).
3. For each i and 1≤j<l_i, ∑_{d∈S}[X^{d−jw_i}]C_i is even. Negative subscripts contribute zero.

It follows that ∑_{d∈S}[X^d]P≡2 mod 4 for every signing. All selected coefficients are even, so one has absolute value at least two. The checker multiplies the finite geometric polynomials directly, modulo four for U and modulo two for each C_i. In particular it does not use the closed partition formula or the elimination software that discovered S.

For example the profile (weight,length) pairs (1,2),(3,3),(5,7),(6,3),(7,5),(16,315),(36,35),(70,18),(2520,2) has the four-position certificate S={8,22,28,29}.

## Complete tree coverage

If leaf i has depth d_i, the root weight is lcm_i(2^{d_i}i). The odd part is always 315. With m=v₂(K), Kraft equality and d_i≤m−v₂(i) give 2^m≥Σ_i2^{v₂(i)}=21. The minimum is m=5, attained for example by [[[[[1,9],[5,7]],[3,6]],8],[2,4]]. For K=10080 the leaf capacity is 32. A subtree with leaf set A rooted at depth d requires Σ_{i∈A}2^{v₂(i)}≤32/2^d by the same Kraft argument within that subtree. The direct verifier enumerates unordered splits, requiring the smallest member on the left to remove mirror duplicates, and prunes only when this capacity inequality fails. It checks each actual root weight. This gives 18,765 labeled minimum-weight trees and 16,062 distinct multisets of block weights and lengths. Equal multisets give the same independently signed polynomial family. The full dual list covers every distinct multiset in canonical lexical order.

The discovery calculation first screens prefixes. The pairs of eliminated and remaining families at each horizon were

| Horizon | Eliminated at this stage | Remaining |
|---:|---:|---:|
| 64 | 4,170 | 11,892 |
| 144 | 5,880 | 6,012 |
| 320 | 3,687 | 2,325 |
| 700 | 1,663 | 662 |
| 1,500 | 359 | 303 |
| 3,200 | 168 | 135 |
| 6,400 | 135 | 0 |

The largest certified degree is 5,043. There are 7,169 distinct dual bit masks across the 16,062 families. A mask is encoded in hexadecimal with degree d in bit d.

## Discovery identity

Let G=∏_{w=1}^9(1−X^w)^{-1} and write p for the coefficientwise binary parity of G. Multiplying the unsigned node identities and canceling internal weights gives

    U=(1−X^K)G ∏_{vertices v}(1−X^{L_v})/(1+X^{L_v}).

Below degree K, its parity is p. On the even positions its second bit is the second bit of G plus the binary coefficients of ∑_v p X^{L_v}/(1−X^{L_v}). The column for b_{ij} on these same positions is the binary series X^{jw_i}p(1−X^{w_i})/(1−X^{w_i l_i}). Gaussian elimination over F₂ either represents the second-bit target or produces a dual mask orthogonal to every column with odd target pairing. This identity accelerates discovery and is unnecessary for checking the certificates.

Run `node tree-minimum-verify.js tree-minimum-duals.json` for the direct proof. To regenerate the certificates, place `tree-polynomial-search.js` alongside `tree-minimum-discover.js` and run `node tree-minimum-discover.js tree-minimum-duals.json`. A certificate is a mathematical obstruction only to its stated block construction.
