# Exact signed distances on complete Borel charts

Let n≥2 and let L,R be determinant-one matrices mod n. One primitive-row join computes simultaneously, for each unit u up to central sign and every b mod n, the truncated projective length of

    L (u⁻¹, b; 0, u) R.

Thus one calculation covers all nφ(n)/2 projective coordinates on this chart for n>2 (all nφ(n) when n=2). The corresponding physical signed lifts have the same length except at projective pure translations, which may instead be handled by the established two signed translation formulas. This extends the fixed-unit [parabolic-line join](primitive-line-join.md).

## Unit normalization over composite rings

Split a possible word into U and W⁻¹ with bounded integral projective lengths. Set X=L⁻¹U, Y=RW. The product belongs to the requested chart precisely when the primitive bottom rows of X and Y span the same projective line over ℤ/n. Each primitive row has a free action by the scalar unit group: a common unit fixing both coordinates must equal 1 by a Bézout relation. Enumerate one representative r of every unit orbit on primitive rows and write row(X)=αr and row(Y)=βr. Primitive rows in the same rank-one direct summand are unit multiples even at nonprime n. If the two top rows are (A,B) and (C,D), the remaining coordinates are

    u=α/β,       b=BC−AD  mod n.

Indeed XY⁻¹ has bottom row (0,u), determinant one and the displayed top-right entry. Changing a halfword sign simultaneously negates u and b. Normalize this last central sign by picking the smaller representative of u and −u. The least total halfword cost in a cell is its exact quotient distance through the cutoff.

## Only one halfword shell is needed

For a cutoff M put a=⌊M/2⌋, b=⌈M/2⌉. All words shorter than a are inserted by testing the left integral matrix directly against the chart (W=I). Each finite geodesic of length d≥a has a prefix of exact integral length a and a suffix of integral length d−a≤b: any shorter integral lift of a subword would shorten the finite word. Hence ordinary pairs need only the outer left sphere.

In addition, the two halfwords cannot have a shared possible last letter. If U=U₀g and W=W₀g are both geodesic spellings, UW⁻¹=U₀W₀⁻¹ shortens by two. The implementation tracks a valid set of final marks using the [two-endpoint positive recurrence](integral-four-endpoint-distance.md). From the parent pair (P,Ps) of distances (x,y), an upper-shear child PL has the final mark t at depth x+1, and PLs has final s at depth x+2. If y<x, the sibling PR is at depth y+2=x+1 and PR t⁻¹=PLs, so PLs also admits final t⁻¹. The lower-shear child PRs has final t⁻¹ at y+1 and PR has final s at y+2; if x<y, its sibling PLs is at x+2=y+1 and PLs t=PR, providing final t. Group right-half records by projective bottom row and final-letter mask; skip buckets having a common final mark. This discards no shortest product. At n=1169 and M=43 it reduces the identity chart from 27,727,110 literal pairs to 5,948,852.

## Output-size time throughout the proved rising prefix for fixed charts

Fix integral L,R, independent of n. For every prescribed projective line of primitive bottom rows, the underlying integer row lifts lie in a rank-two lattice of index n. Indeed det(v,w)=0 mod n for a primitive fixed representative v defines the kernel of a surjection ℤ²→ℤ/n. The lattice contains at most 2+O(H²/n) ambient-primitive integer vectors of Euclidean norm at most H, uniformly in its shape.

For this bound choose a shortest nonzero lattice vector h. On the line of h there are at most two ambient-primitive integral vectors. Each other candidate lies on det(h,w)=kn with 0<|k|≤|h|H/n. On a fixed such line successive lattice points are at least |h| apart; at most 1+2H/|h| fit. If any candidate exists then |h|≤H, giving the asserted bound.

Charge a matched pair to its larger transformed integral Frobenius norm H. For each of the O(1+H²/n) candidate literal opposing rows the top rows differ by powers of t, and at most O_{L,R}(M+1) can come from the indicated halfball since |t^j|=|j| integrally. Sum this bound using the [exact squared-entry transfer](integral-entry-moments.md). For M=O(log n), m=⌈M/2⌉ the simple exact census on a fixed chart costs

    Õ(n² + φ^m + ρ₂^m/n),     ρ₂<2.75685543.

This guarantees Õ(n²) time through c log n for every c≤6/log ρ₂ (approximately 5.917); it is subcubic for c<8/log ρ₂ (approximately 7.889). The output contains nφ(n)/2 coordinates. The pure signed exceptions can use a companion chart as before. This estimate for fixed integral L,R is separate from the correctness of the oracle, which works for arbitrary determinant-one modular L,R.

## Disjoint original signed coordinates

Fix R=I and let L be a marked lift mapping the pole [1:0] to a chosen projective target w. The matrices of the corresponding Borel chart are precisely those carrying that pole to w. Thus different target lines yield disjoint subsets of the actual group. Reflection by diag(1,−1) handles the companion target for free. Removing the pure point rows (in the identity chart u=1) ensures that every remaining quotient cell has exactly two original physical states of the computed distance. The [verifier](verify-borel-charts.mjs) tests the oracle against independently exhaustive projective marked distances on 13,632 output coordinates for n=2,…,35, including zero divisors. Three challenging sixth signed comparisons are:

| n | D | Certified h[D−6] | h[D−5] | Chart queries |
|---:|---:|---:|---:|---:|
| 1029 | 48 | 1,026,222 | 1,022,974 | 74 |
| 1151 | 49 | 1,346,354 | 1,324,880 | 49 |
| 1169 | 49 | 1,700,562 | 1,682,534 | 61 |

These bounds count exact signed states on the chosen projective lines. The smaller-rank coefficient under study is never read to produce the lower bound; the immediately larger-radius coefficient gives only the target at which to stop. The unrestricted all-modulus unimodality claim remains open.
