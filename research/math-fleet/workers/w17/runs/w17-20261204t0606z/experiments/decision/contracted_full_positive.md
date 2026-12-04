# Strict exclusion of all 12-positive-support equality witnesses

Combine the >=13 exclusion and 12-support classification from a5969a0637c8120fac4c6f870c2fdcb386ccf2a1 / 7ac8978f5ebcac28c3c45d245160167e67fccd37 with the augmentation script 8f9b549fafaced6d1952e102d27e539f0c9fa1ca and proof e6cff9937986b9205fa64ae5089c5fc3191e2243. A putative alpha=2/5, b=1/25 weighting on exactly 12 positive Vega vertices folds to a positive weighting on the contracted Petersen core with the same alpha and b. Its four independent cell vertices have row and column sums 1/5. The present argument rules out that positive core.

Let x0 >= x1 be the endpoint weights of one of the two disjoint outside edges. Let t=max(y0,y1) and m=min(y0,y1) for the other. The hub is h. Write x_i=1/5-e_i, so 0<=e0<=e1. The independent sets consisting of the hub and one endpoint of each edge have mass <=2/5. Since h+x0+x1+y0+y1=3/5 these inequalities imply e_i<=m for both i. Thus e1<=m<=t.

For 0<t<=1/10 construct two bounded halves. First choose the column endpoint of weight t and choose a cell row where its neighboring cell weighs at most 1/10 (the two cell weights in the column sum to 1/5). Take the full row, the opposite x endpoint of weight 1/5-e, and the chosen y endpoint, then take 1/10+e-t from the hub. This amount is nonnegative and fits because h minus that residual is 1/10+e_other-m >=0. The only internal edges join the row to the selected y endpoint or the hub. Its unordered energy is at most 1/50+e/5-t/10 <=1/50+e1/5-t/10.

Second take the full 3/5 mass on all five non-cell vertices except remove 1/10 from x1. This fits because x1=1/5-e1>=1/10. Its unordered energy is x0(x1-1/10)+y0*y1. Subtracting 1/50 gives -e0/10-e1/5+e0*e1+y0*y1 <= -e1/5+t*t. Taking the mean of the two upper bounds and converting to ordered energy yields

b <= 1/25 - t(1/10-t).

In particular 0<t<=1/20 gives b<=1/25-t/20, a strict gap. The t=0 boundary is genuinely allowed to be a balanced C5 blowup.

For t>=1/20 the updated contracted_cover.cpp independently computes b<=3999/100000 for all admissible REAL weights, including their boundary, by the fixed-capacity box argument in the previous note 94b92f8d9749a795fbb051966b0388419d04ced0. Its optional fourth parameter specifies endpoint coordinate 3 (y0) or 4 (y1). The optional fifth parameter is the lower bound as an integer percentage. Both inequalities tested in separate complete runs cover the disjunction t>=1/20. The normalization x0>=x1,y0,y1 and u>=1/10 follows from the row/column swaps and transpose: first send a heaviest outside endpoint to x0, then interchange columns as needed; the latter fixes x0. A positive core has t>0. These two cases prove b<1/25, contradicting propagated equality.

Replay:
g++ -std=c++17 -O3 -Wall -Wextra contracted_cover.cpp -o contracted_cover
./contracted_cover 0 3999 5000000 3 5
D 163840 min C5 deletion 0/100 bound 3999/100000 nodes 2629 feasible leaves 1074 infeasible leaves 241 unresolved 0 certified 1
./contracted_cover 0 3999 5000000 4 5
D 163840 min C5 deletion 0/100 bound 3999/100000 nodes 3159 feasible leaves 1275 infeasible leaves 305 unresolved 0 certified 1

This excludes true equality at alpha=2/5 on support >=12, based on the external exact linear and interval computations and the analytic inequalities. It does not establish the full H1 target for strict alpha<2/5. There is no Lean kernel receipt for this equality classification.
