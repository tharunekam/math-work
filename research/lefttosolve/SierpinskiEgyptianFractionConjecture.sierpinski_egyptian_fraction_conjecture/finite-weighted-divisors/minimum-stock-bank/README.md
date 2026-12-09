# Minimum number of stock Type I families for the finite weighted-divisor obligation

For 10¹⁵ < p ≤ 10¹⁷, p≡1 (mod 278460) and the 25 masks in the accepted proof, exactly 649 of the 859 original Type I families are necessary and sufficient. Here a family (a,d,f) can serve p if f divides 5a²d+1 and 5ad divides p+f. These conditions refer to this particular stock bank. Other Egyptian-fraction constructions can use different families.

The upper certificate lists 649 triples. The verifier traverses 77,280 CRT progressions and checks all 135,506 masked integers in the interval. For each it constructs x, y, z and the two divisors, checking the strict order, the exact identity 5xyz=p(xy+xz+yz), and the weighted divisibility.

The lower certificate lists 649 explicit masked inputs. The verifier tests all 859 original families on each. Exactly 586 inputs allow only one family, 59 allow two, and four allow three. The resulting 649 nonempty choice sets are pairwise disjoint, so every cover of these inputs contains at least 649 distinct families. Verification uses neither the search algorithm nor an external optimization package.

Run `node verify.mjs ORIGINAL_LEAN certificate.json` using the source under `verification/oma-publication/proofs/` in this repository. The original proof is stock Git blob 4ad8376080b3ef3fe8676209c38dd35a551238f7.
