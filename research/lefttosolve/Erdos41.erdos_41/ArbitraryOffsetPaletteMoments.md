# Arbitrary finite offset palettes and common-center patterns in B_h sets

Let A be an ordinary B_h set in an abelian group, h≥3. Let S be a finite set of offsets. Remove 0 from S to count only distinct sites; retaining it on the right of the bounds only enlarges sumsets. For a∈A put d_a=|{b∈A : b−a∈S, b≠a}|, and let G=Σ_a d_a. The B₂ consequence of B_h makes each nonzero signed difference determine its ordered site pair. Thus G≤|S|. All following counts are finite even for infinite A.

Let k=h−2≥1. For each a with d_a>0,
use the ordinary binomial coefficient, with binomial(n,k)=0 if n<k. Then

    Σ_(a:d_a>0) d_a binomial(d_a+k−2,k) ≤ (k+1) |(k+1)S|.    (1)

For h=3 this gives the particularly simple bounds

    Σ_a d_a(d_a−1) ≤ 2|S+S|,       Σ_a d_a² ≤ 2|S+S|+|S|.  (2)

**Exact shared-anchor argument.** For any finite F⊂A with M≥2 sites, take each directed site pair a→b with offset in S. Choose a multiset of k anchors from F excluding a. There are at least binomial(M+k−2,k) such multisets per edge. Emit the label sum(anchors)+b−a. The label lies in kF+S and outside kA: equality to a k-term old sum would give equal (k+1)-sums, although the negative site a appears only on the right. Equality of two labels cross-adds to an equality of h-sums. All positive sites on each side of the original signed labels differ from its sole negative site, so the B_h condition first recovers the negative site, then the unordered multiset of k+1 positives. At most k+1 choices of the distinguished head b remain, each determining the anchor multiset. Therefore

    G binomial(M+k−2,k) ≤ (k+1) |(kF+S) ∖ kA|.               (3)

If some degree is at least two, choose F as the neighbors of a maximum-degree center x. Since F⊂x+S, one has kF+S⊂kx+(k+1)S. Monotonicity in M proves (1). If all degrees are ≤1 the left side of (1) is zero. This proof uses k free anchors and one directed edge; no random coloration or torsion hypothesis is needed.

For d≥2, k! binomial(d+k−2,k)=(d−1)d⋯(d+k−2)≥d^k/2. The number of singleton-degree sites is at most |S|. Hence

    Σ_a d_a^(h−1) ≤ 2(h−1)! |(h−1)S| + |S|.                (4)

For any h−1 independent finite palettes S_j with sizes and sumsets on the right, Hölder gives a bound for Σ_a ∏_j d_a(S_j) by the geometric mean of the h−1 corresponding right-hand sides. The product counts labeled neighbor tuples around a common center; two target sites may coincide. At h=3 use the sharper (2) for each palette. In particular two translated integer intervals of diameters H,J allow at most sqrt((5H+3)(5J+3)) such configurations simultaneously, independent of either translation and the size or span of A.

For comparison the [all-order centered-gap argument](AllOrderGapRankAllocation.md) permits *several* directed edges in a single label. Its odd-order bound controls a power of G, whereas (3) controls a higher power of the nearby population for one edge, and works directly for arbitrary offset sets. Both yield uncapped rank-allocation consequences. Taking S to be an integer interval gives (2) with 2|S+S|≤4H+2 and |S|≤H+1. The [native interval regression](verify_translated_rank_patterns.js) and [receipt](receipts/translated-rank-patterns.json) exercise 605,115 cubic translated moments, plus orders 2, 4 and 5. The [separate exhaustive palette audit](verify_arbitrary_offset_palettes.js) covers every offset subfamily of the represented signed differences for the tested small finite rows.

At h=3, the three-site model F={0,1,3} is Sidon and fails B₃ because 3=1+1+1=0+0+3. It nevertheless satisfies (2) for every finite palette, since every d_a≤2 and Σd_a≤|S|. This finite example isolates the logical information lost on replacing exact identity of the individual signed fibers by their aggregate cardinal bound. It does not decide whether additional full-palette conditions and quantitative critical growth can coexist at infinite depth.
