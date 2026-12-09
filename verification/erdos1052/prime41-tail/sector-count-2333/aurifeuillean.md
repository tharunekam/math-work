# Counting sectors from the actual binary factors

Let u be odd with 25 not dividing 4^u+1. Take distinct pairwise coprime odd indices r dividing u with r at least 5. For m=(r−1)/2 and t=2^m, the two components of 4^r+1 are 2t(t−1)+1 and 2t(t−1)+1+4t. Exactly one contains 5. The proof divides that side by 5 and labels the two values 2r and 2r+1, giving the label 2r to the side which originally contained no 5. Both are greater than 1 and five-free. Their product is (4^r+1)/5. For distinct indices the stripped products have gcd 1. The proofs work for unbounded indices.

With the ordinary prime factorization of the global binary factor, the multiplicity-one supplier cover and the ten known ordinary vertices and their successor edges, rooted_aurifeuillean_counts constructs both rooted descendant forests at every index and their unique labels. It proves that at most four forests meet the ten known vertices. For k indices at least 2k−4 of all sectors and at least k−4 of the no-five sectors avoid the core. All subtractions are in the natural numbers. No assumption on seed-set disjointness, nonemptiness, factor ownership, or the resulting counts is needed.

The analytic bounds for these sectors need additional Euler-product inequalities. See [strict Lean and kernel receipts](aurifeuillean.json).
