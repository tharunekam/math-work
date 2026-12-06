# Weighted anchor-support deficit and a genuinely diagonal profile obstruction

Independent W16 support, following BoundaryProfileCircuits.md. The prior strict obstruction used the asymmetric blue-triangle case. The following new counting argument gives a strict obstruction already for diagonal R(4,4), using degree and *same-color* codegree bounds, not an arbitrary-pin assumption.

## Exact weighted inequality

Let S be any red clique of size m in a finite two-color complete graph. For each exterior vertex w write B_w for its blue support in S. Fix an exterior vertex v, put b=|B_v|, k=m-b, W=N_B(v) minus S, d=|W|. Let T_R bound the common red neighborhood size of every red edge, and T_B the common blue neighborhood size of every blue edge. No codegree assumption on an opposite-color edge is needed. Define
    L = sum_{j in S minus B_v} max(0, deg_R(j)-T_R-b-1).
For a red pin j of v, the red neighborhood of j outside S and distinct from v has size deg_R(j)-m. At least k-1 of the common red neighbors of the red edge jv lie in S. Therefore
    |W intersect N_R(j)| >= max(0, deg_R(j)-m-(T_R-(k-1)))
                          = max(0, deg_R(j)-T_R-b-1).
For a blue pin i of v, |W intersect N_B(i)| <= T_B. Counting the support size of each w in W by its membership among the red and blue pins of v gives the exact identity
    sum_{w in W} |B_w| =
       k*d - sum_{j in S minus B_v}|W intersect N_R(j)|
           + sum_{i in B_v}|W intersect N_B(i)|.
Consequently for every integer p>=0,
    sum_{w in W} max(0,p-|B_w|) >= L-b*T_B-(k-p)*d.   (1)
This follows by bounding the sum from below by p*d minus the support mass. In a red-K_r/blue-K_s avoider choose T_R=R(r-2,s)-1, T_B=R(r,s-2)-1 when r,s>=3, as in the checked common-neighborhood machinery. If S has size r-1, every exterior support is nonempty, and p=2 counts exactly the blue exterior neighbors of v having singleton support. With k>=2 and a bound D_B on blue degrees, d<=D_B-b, giving
    # singleton-support blue neighbors of v >= L-b*T_B-(k-2)*(D_B-b). (2)
Replacing W by the whole exterior minus v gives a necessary profile-only constraint for every v. Keeping W makes the inequality a graph-realizability condition. The pin degrees are themselves determined by the profile. All quantities are finite integers. No independence or uniformity hypothesis is used.

## Strict diagonal obstruction at R(4,4)

Assume an avoider of red K4 and blue K4 on 17 vertices. Every vertex has exactly 8 red and 8 blue neighbors: each color's neighborhood has at most R(3,4)-1=8 vertices. Likewise T_R=T_B=R(2,4)-1=3 are valid upper bounds. (The numerical inputs R(2,4)=4, R(3,4)=9 are classical exact finite values; this conditional calculation only needs their upper bounds.) Fix a red triangle S. For a singleton-support vertex v, b=1,k=2 and L=2*(8-3-1-1)=6. By (1) with p=2, v has at least three blue neighbors **within the singleton-support population**. Since no blue K4 is allowed, a nonempty singleton population of size at most four is impossible: size <=3 cannot have minimum internal degree 3; size 4 would be blue complete. Thus every red triangle has either no singleton supports or at least five.

Now take the seven mask multiplicities indexed by 1,2,3,4,5,6,7:
    (1,1,4,2,3,3,0).
There are 14 exterior vertices, and every anchor has eight blue neighbors and eight red neighbors (including its two fellow anchors). All pure-red pin constraints pass:
    #{w:B_w intersect P=empty} <= R(4-|P|,4)-1-(3-|P|)
for every nonempty P subset S. All one-blue-pin mixed constraints pass:
    #{w:i in B_w, B_w intersect P=empty} <= R(4-|P|,3)-1
for every i in S and P subset S minus {i}. Use R(1,4)=R(1,3)=1, R(2,4)=4, R(2,3)=3, R(3,4)=9, R(3,3)=6, R(4,3)=9. Nevertheless four singleton vertices would necessarily form a blue K4 by the preceding argument. This gives a strict obstruction at an actual diagonal Ramsey order beyond those pure and mixed anchor capacity tests. It does not contradict existence of R(4,4)-critical graphs; only the proposed profile is impossible.

The exact enumeration of all nonnegative seven-part compositions of 14 finds seven ordered profiles satisfying these local capacities. Exactly three have four singletons, and all three are excluded by (1); the four survivors have five or six singletons. This is an exclusion, not a realizability claim for the four survivors. In particular the minimum-degree result alone does not exclude five singleton vertices. The argument is independent of a SAT solver: the original profile was identified with a numerical MILP search, but the contradiction is the elementary proof above.

## Scope and reproduction

Run node check_weighted_anchor_deficit.js to reproduce all integer assertions and the complete seven-part composition enumeration. It checks all labeled graphs of orders 2 through 6, all nonempty proper red cliques of size >=2, every exterior vertex, and all integer thresholds 0 through m+1. The actual graph-specific same-color codegree maxima are used. The small-graph checks supplement the general proof, not replace it. WeightedAnchorDeficit.lean is a draft of the abstract finite-sum transfer; it has not been kernel-checked. The genuine Ramsey specialization and exact profile argument above are written mathematics. The inequality does not imply the separated-scale diagonal estimate: for large r the bound (2) can be negative, and the full distribution of supports on blue edges would need additional constraints. Both Erdos77 parent goals remain open. The W16 primary lease and branch are untouched. No upstream filing is warranted.
