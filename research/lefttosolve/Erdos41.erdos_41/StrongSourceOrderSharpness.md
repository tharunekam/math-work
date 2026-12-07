# Sharp source order for inserting a prefix into an unchanged tail

The cofinite-tail part of [StrongSourcePrefixTransplant.md](StrongSourcePrefixTransplant.md) holds for every source of order 2h−1. That order is necessary. More strongly, for h≥2 and every finite set E of integer targets there is an infinite positive B_(2h−2) sequence A with the following property. Every z∈E has infinitely many representations

    z = u₁+⋯+u_h − v₁−⋯−v_(h−1)

on pairwise disjoint blocks of 2h−1 distinct sites of A. In particular no finite deletion of A allows one to adjoin any z∈E that lies outside the retained row and preserve B_h. One may take every site of A above any prescribed finite lower bound.

Taking E={0,−1,…,−R} gives a single positive B_(2h−2) row on which adjoining the zero prefix fails after any finite thinning and any translation by an integer r∈[0,R]. The source may depend on R. This shows both sharpness for a fixed unshifted tail and sharpness against a uniform bounded choice of translations.

## Construction

Let H=2h−2 and C=max({0}∪{|z|:z∈E}). Use a radix p>2H(C+1)+2. Enumerate the elements of E repeatedly, using infinitely many separate blocks for each one. An empty E imposes no target requirement. Assign to each block 2h−2 consecutive, previously unused powers p^e with positive exponents. Choose any h of these powers as the positive sites U, including the largest power. The other h−2 are negative sites V₀. Complete the block by appending the negative site

    v_* = sum(U) − sum(V₀) − z.

All sites are positive and can be made arbitrarily large by starting at a larger exponent. In particular one can arrange A∩E=∅. The largest basis power dominates the sum of all smaller powers and |z|. The asserted target relation follows directly. Distinctness of all the sites also follows from the coefficient argument below applied to one-term sums.

## Verification of the ambient B_H property

Compare two H-term sums, allowing repetitions. Mark their sites by signed integral multiplicities c. Summing |c| over all labeled sites costs at most 2H; the signed cardinality is zero. Expand the special site v_* in each block. The constant part of the proposed equality is −Σ c_* z. Its absolute value is at most 2HC<p. Every positional term is divisible by p, hence the constant part vanishes. At a basis power the coefficient is c_i+c_* for i∈U, or c_i−c_* for i∈V₀. Each coefficient has absolute value ≤2H<p. Starting at the least occupied exponent and reducing successively modulo p forces every coefficient to vanish. No assumption of algebraic independence or limiting generic position is needed.

In each block all signed multiplicities are thus a single integer multiple m of the target pattern, with entries +1 on h sites and −1 on h−1 sites. Such a block contributes m to total signed cardinality and (2h−1)|m| to the total absolute multiplicity. Since Σm=0, a nonzero family would have total absolute multiplicity at least 2(2h−1)>2H. This contradicts the original equality budget, proving the two H-term multisets equal. The same argument at each order ≤H verifies that distinct labels really denote distinct natural numbers.

Deleting finitely many sites leaves infinitely many intact blocks of every fixed target. Adding z then gives the nontrivial h-sum equality ΣU=z+ΣV. After translation by r, the signed sum of the translated block is z+r because its two sides differ in cardinality by one. For z=−r the same obstruction excludes 0. Taking h=3 gives an explicit infinite B₄ set for which no finite thinning allows the insertion of 0, even when one may choose any translation from a prescribed finite interval. By contrast every B₅ source admits a cofinite unchanged tail behind every finite B₃ prefix.
