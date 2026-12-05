# Exact two-child bound for each marked direction of the original signed word metric

Throughout, n is a principal level, G=SL₂(Z/n) has the four registered letters S,S⁻¹,T,T⁻¹, and g_d is the size of its original word sphere. For a fixed letter a, let c_a(d) count vertices of rank d admitting at least one geodesic beginning in a. For every n and every d≥4,

    c_a(d) ≤ 2 c_a(d−1),       3 c_a(d) ≤ 2 g_(d−1).

The cutoff is sharp for both assertions. At n=4,d=3, g₂=10, c_T(2)=c_S(2)=3 and c_T(3)=c_S(3)=7. At a terminal rank D≥4, write e_a for the number of terminal vertices whose right a-step stays terminal. Then 3(g_D−e_a)≤2g_(D−1). In particular any terminal nondecrease needs horizontal a-steps at at least one third of the terminal vertices, separately for each registered letter. This estimate concerns directional counts. The comparison of complete successive spheres in the general odd middle and terminal ranges remains open.

## Sector parents in the projective quotient

Use Q=G/⟨−I⟩, s,t for the images, and C_a(d) for its corresponding count. There are three projective letters s,t,t⁻¹. Every vertex in the a-sector of rank d has a parent in the same sector of rank d−1, by removing the last letter of an a-initial geodesic. Each such parent has at most two candidate children. Write

    L_a(d)=2 C_a(d−1)−C_a(d) ≥ 0.

A sector parent with at most one candidate child supplies one unit of L. Two distinct parents with a common candidate child also supply at least one unit if each has at most two candidates. One can instead assign a single canonical parent to every sector child and use discarded continuations. Order shortest spellings starting in the designated a by reading from the right, preferring s over the translations at the first difference, and choosing consistently between t,t⁻¹. The canonical spelling is prefix-compatible since replacing its prefix by a preferred spelling preserves its initial letter and improves the whole word. When a parent of length at least three admits a designated-sector spelling ending in s, its canonical spelling ends in s. The penultimate letter is some tᵋ after the designated first position. Appending s cancels; appending tᵋ loses to the alternative ending in s, by tᵋ s tᵋ=s t⁻ᵋ s. Thus this parent has at most one assigned child.

## The exact two lift corrections

The cases n≤2 have diameter at most three (the n=2 graph is a six-cycle). Assume n≥3 and let m=⌊n/2⌋. For the pure projective translation indexed by j mod n put k=min(j,n−j), H_j=|tʲ|. We use the central-delay classification of the W03 signed/projective comparison, preserved at math-work c6c18b6bbd86f4715256e2c8d8b6f50f6e4555a4. All nontranslation vertices have equally distant lifts. The pure short and long lifts have lengths H_j and H_j+δ_k, where for 0≤A≤B≤m

    δ_k=2 for k≤A,       δ_k=1 for A<k≤B,       δ_k=0 for k>B.

On δ_k>0, H_j=k, the short lift is Tʲ, and every shortest projective spelling is pure. The rotate-translate neighbor has |s tʲ|=|tʲ s|=k+δ_k−1 there. On δ_k=0, some shortest spelling of the translation contains s. By cyclically moving any initial translations to its end one gets such a spelling starting with s (translations commute with its product), so |s tʲ|=H_j−1. At even levels δ never equals one, so A=B. Reflection and inversion identify the values for opposite translation exponents, and left/right sector counts as needed.

Set Δ_a(d)=c_a(d)−2C_a(d). A directional count is the number of exits from the superlevel of rank d by a fixed generator. In passing from the double projective superlevel to the signed superlevel, add exactly the long lifts with H_j<d≤H_j+δ_k. All changed points are on the pure negative translation circle. For a rotation, these inserted points have two neighbors under the rotation and its inverse, at the common rank H_j+δ_k−1, outside the pure translation circles. Adding the point changes the number of exits by +1 if its long height is d, and by −1 if its long height exceeds d. Let w_k be the number of cyclic exponents of radius k, with zero beyond m. For 1≤k≤m this is two, except at the even antipode where it is one. At r≥3 the resulting formula is

    Δ_S(r)=w_(r−2)·[r−2≤A]
            +w_(r−1)·([A<r−1≤B]−[r−1≤A]).

The counts for S and S⁻¹ are equal because inverses of a permutation have equal exit counts on a finite set.

For the translation the correction is the change in the number of positive exits on one cyclic axis. Write τ=2 if B<m, and τ=1 if B=m (the two outer inserted intervals join at the antipode, including the adjacent odd antipodal pair). For r≥3 the only possible nonzero values are

* at r=B+1, Δ_T=τ if B=m or H_(B+1)=B, and zero otherwise;
* at r=B+2, Δ_T=τ if A=B, and zero otherwise.

Indeed while r≤B the added exponents continue the already selected outer intervals toward 0, preserving their number of boundaries. They do not meet at 0 for r≥3. At B+1 the inserted interval on each side creates an exit precisely when its outer neighbor is below the cutoff; at B=m the joined interval creates one. If B<m, this neighbor has height B or B+1. A height at most B−1 would yield a shortest spelling of tᴮ containing a rotation after taking one more backward step, since the shortest pure length of t^(B+1) is B+1. This contradicts δ_B>0. At B+2 only the delayed exponents of radius B can still be inserted. Both outer neighbors have height below the cutoff, or the inserted indices themselves meet at the antipode. Beyond that radius there are no inserted points. Opposite translation directions have the same exit count.

Subtracting the projective recursion reduces the signed result to

    Δ_a(d)−2Δ_a(d−1) ≤ 2L_a(d).

The following list accounts for all its positive left sides. The stated bounds apply separately in the two directions; an A+2 and B+1 transition may occur at the same radius. For rotations the list follows by substituting the multiplicities 2,1,0 in their displayed formula. More explicitly, away from the even antipode the two consecutive δ=2 contributions cancel, a first δ=1 rank following an inner δ=2 rank can contribute four, the remaining δ=1 ranks contribute two, and the last δ=2 class when A=B contributes two. With A=B=m even, Δ_S(m+1)=Δ_S(m+2)=1. This also explains why, at d≥4, where all multiplicities used involve positive radii, no initial identity exception appears.

| Direction and transition | Positive part bounded by | Lost projective child incidences |
|---|---:|---|
| S, d=A+2 and A<B | 4 | The two distinct parents s t^(±A) have rank A+1 and start in s. The backward translation is a predecessor and the forward translation has rank A+1, since δ_(A+1)=1. Each parent has at most one child. |
| S, d=B+2 and A=B | 2 | The parent s tᴮ has rank B+1 and starts in s. Its backward translation is a predecessor. If B<m, its forward translation has height H_(B+1)−1≤B, by δ_(B+1)=0. If B=m, its forward translation wraps to s t^(-m) for odd n, or s t^(-(m−1)) for even n. Their ranks are at most B+1. The parent has at most one child. |
| S, d=m+1 and A=B=m at even n | 1 | The distinct parents s t^(±(m−1)) have rank m. Both forward continuations give the same vertex s tᵐ at rank m+1. |
| T, d=B+1 with Δ_T(d)>0 | 2 | The parent tᴮ has rank B, belongs to the positive T-sector, and its backward translation goes inwards. Its forward translation is horizontal if B<m and H_(B+1)=B, horizontal at the odd antipode, or inward at the even antipode. At most one child remains. |
| T, d=B+2 and A=B | 2 | The parent tᴮs has rank B+1 and a spelling beginning in t and ending in s. Here B≥2, so its length is at least three. The colex rule proved above discards one continuation. |

If a listed bound for Δ(d)−2Δ(d−1) is positive, the indicated parents supply at least half this amount in L. This proves the signed two-child bound. On the preceding signed rank, a fixed left multiplication moves exactly c_a(d) vertices up and exactly c_a(d−1) vertices down: equality of the two directed boundary sizes of a finite superlevel proves the up-count. The two subsets are disjoint. Consequently c_a(d)+c_a(d−1)≤g_(d−1), which yields the stated two-thirds bound. At the terminal rank inversion identifies the first-letter count with the number of downward right a-steps; all remaining steps are horizontal.

## Replays

The companion signed-directional-cutoff.mjs first uses the registered matrices to compute the actual signed and projective distances independently of the cutoff proof. Its second check enumerates abstract cutoffs, including ones which may not arise at any physical level, and compares the displayed correction bounds with the exact two circles and rotation formula. The finite checks are independent corroboration of the universal argument. They do not certify the entire original unimodality target.
