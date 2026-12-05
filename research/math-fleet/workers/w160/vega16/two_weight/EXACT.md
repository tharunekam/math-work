# Exact sparse halves for the two-weight Vega16 graph

Give each of the eight core vertices capacity a and each of the eight crown vertices capacity b. A fractional half has mass 4(a+b). In this note E counts each edge once. Ordered energy in the registered theorem is 2E.

For b>0 put r=a/b. The exact minimum of E over fractional halves is

| Range | Minimum |
| --- | --- |
| 0 ≤ r ≤ (√5−1)/2 | a²+4ab |
| (√5−1)/2 ≤ r ≤ 2/3 | 3ab+b² |
| 2/3 ≤ r ≤ 1 | 3a²−2ab+3b² |
| 1 ≤ r | a²+3b² |

For b=0 the minimum is a². The zero-capacity case follows directly. In particular the earlier selector on the heavy, equally weighted core and crown attains the actual minimum at every point of this entire family. The two middle branches apply at unequal positive core and crown weights. The smaller branch on [1/2,2/3] changes when a²+ab=b².

At an extreme half every coordinate except a possible pivot is either zero or saturated. For a saturated mask containing k core and l crown vertices the pivot receives t=(4−k)a+(4−l)b. Its feasible cone is specified by 0≤t≤a or 0≤t≤b. If the induced edge counts are (i,j,k') and the pivot has (d,e) neighbors of the two types inside the mask, the unordered energy is ia²+jab+k'b²+t(da+eb). The 524,288 mask-pivot pairs produce 22,204 distinct joint records for the individual and complementary costs.

The exact lower bound is checked on 13 rays and the cones between successive rays. Every endpoint feasibility constraint has constant sign in the interior of a cone. For a homogeneous quadratic to dominate a candidate lower bound throughout a cone, it suffices that their polarized difference be nonnegative on both bounding rays and on the mixed ray pair. Expanding at nonnegative linear combinations gives the claim. Checks at isolated boundary rays cover extreme halves that exist only at one ratio. Explicit attaining masks and pivots are verified for each piece. The heavy case uses mask 18808 and pivot 15.

The minimum of E(s)+E(w−s) over extreme halves equals twice the lesser of a²+4ab and a²+ab+2b². Both attaining partitions select exactly four vertices of each type on each side, using masks 27151 and 27000. For arbitrary fractional halves the same reduction to extremes follows by transferring mass between two fractional coordinates until one is zero or saturated. Along any such transfer both E(s) and E(w−s) have nonpositive quadratic coefficient, so at least one endpoint cannot increase their sum. This finite argument also works for E(s) alone and is already formalized for that functional in the W17 rounding theorem.

Run `python two_weight/envelope.py` from the Vega16 directory to replay all integer checks. This is a result on the two-weight graph. Arbitrary capacities in the registered 16-vertex problem remain open.

## Stability for arbitrary capacities

Let w be any normalized nonnegative capacity and let w₀ have a on the core and b on the crown, with 8(a+b)=1. Put D = 1 − ∑ᵢ min(wᵢ,w₀ᵢ), the total variation distance. An extreme half for w has combined ordered energy with its complement at most

    4 min(a²+4ab, a²+ab+2b²) + D − D²/2.

More generally, transport any two complementary reference halves. At each coordinate retain as much of the first side as fits, then retain as much of the second side as fits in the remaining capacity. The total retained mass is exactly ∑ᵢ min(wᵢ,w₀ᵢ). Complete the first half between its retained lower bound and the capacity available after reserving the second side. Its complement automatically retains the second side. If the mass deficits are d and e, then d+e=D. The ordered energy increments are at most d−d² and e−e² because adding nonnegative mass costs at most its increase in the complete relation. The claimed transport bound follows from d²+e² ≥ D²/2.

For extreme rounding, write the combined energy as 2Q(s−w/2)+Q(w)/2. W17's transfer inequality applies to this translated vector even when it has negative entries. Orient each transfer by translated neighbor sums and stop when at most one coordinate is strictly between zero and capacity. This preserves the paired upper bound while supplying the precise mask and pivot from the registered obstruction.

When a≥b the mixed cut has combined ordered energy at most 1/16, since ab≥b². Any weighting satisfying the strict paired hypothesis must therefore satisfy D−D²/2>7/400 for every normalized heavy-core two-weight reference. In particular D>1/57. These are full-dimensional exclusions from the registered problem. The pinned Lean source and execution are tracked separately from the unrestricted proof.
