# Exact finite threshold for all-mark multiaffine recovery is floor(L/2)+2

On a nonempty product of original physical arithmetic progressions of side lengths L_i≤p, suppose every nonempty actual i-fiber of S has at least floor(L_i/2)+2 marks, and g:S→V is separately sixth-Freiman into an F_p-vector space. Then ONE physical multiaffine polynomial agrees with g at EVERY mark. There is no asymptotic loss, no dependence on dimension in the threshold, no lower scale condition beyond feasibility, and the side lengths may be arbitrarily unequal. For each equal side length L≥4 and each n≥2 the conclusion can fail if every fiber has floor(L/2)+1 marks. Thus even the first integer strictly above half does not suffice, and the next integer is optimal.

The affine-coordinate and sequential filling arguments in strict-majority-rows-force-exact-global-multiaffinity.md apply verbatim. Indeed the one-axis proof only needs 2(|R|−1)>diam(R), immediate for this threshold. The new point is the following exact finite two-dimensional incidence argument.

## Choose the anchor pair by averaging

Fix a nonempty plane with axes of sizes X≤Y. Exchanging the axes if necessary is legitimate because the desired conclusion is agreement on the whole plane, including each occupied column's unique full extension. Suppose occupied x-rows have at least d_Y points and occupied y-columns at least d_X points. The sufficient condition is
  d_Y (2d_X−X−1)>X−1,
with d_X,d_Y≥2. It holds at the displayed floor thresholds since 2d_X−X−1≥2 and 2d_Y>Y≥X.

Fix one occupied row x₀. For each of its ≥d_Y neighbors y there are ≥d_X−1 different other occupied x rows through y. Summing across all X−1 choices of the second row gives some x₁≠x₀ whose number a of common neighbors satisfies
  a(X−1)≥d_Y(d_X−1).
Write A for this common set. In particular a>0, and under the stated sufficient condition a(2d_X−X−1)>d_X−1. For the floor thresholds and feasible X≤Y, a≥2: if X≥3 then d_Y(d_X−1)>X−1. Feasibility excludes X≤2. Alternatively a=1 is incompatible with the last strict inequality since d_X≤X.

Interpolate the two genuine row-affine formulas in x to produce P on the entire plane. Every y∈A has its full original column-affine formula equal to P(·,y), with the two distinct x values as witnesses. Let G consist of the x rows meeting at least two columns in A. Each such row agrees identically with P. Write r=|G|. The elementary double count is
  d_X a ≤ r a + X−r.
If some occupied column does not agree with P, its genuine support has at most one x in G, since two would determine its full affine column formula. Its ≥d_X sites therefore imply r≤X−d_X+1. Substituting this into the preceding double count gives
  d_X a ≤ (a−1)(X−d_X+1)+X,
  (2d_X−X−1)a ≤ d_X−1,
contrary to the strict anchor bound. Every genuine column is consequently equal to P on its whole affine extension. This works over any field and for any vector-valued affine data.

On an original n-dimensional slice the occupied row lower bounds persist under coordinate filling: an occupied projected row contains the image of an entire previous occupied row along the same axis. The plane result ensures every projected row remains genuinely affine after filling. Repeating all n coordinates fills the whole product; interpolation using two points per coordinate gives the claimed single physical polynomial and exact agreement on S.

## One fewer mark fails, including for finite odd lengths

For L≥4 partition one physical index interval I into disjoint sets A,B, of sizes floor(L/2) and ceil(L/2), both at least two. On the first two coordinates keep
  (A×B) ∪ (B×A) ∪ {(x,x):x∈I},
and take the full product with the other n−2 intervals. Put g=0 on A×B, g=x−y on B×A, and g=0 on the entire diagonal. These definitions are compatible with both affine formulas at the diagonal. Every genuine first or second fiber has size at least floor(L/2)+1: it consists of the opposite block together with its own diagonal site. For fixed x or y the original values follow one affine formula on its whole domain, so every Freiman order holds. The other fibers are full and constant. The x−y formula is in the original field coordinates; the axes can be the same standard interval with common step one.

No global multiaffine P can agree on all genuine sites. Holding the other coordinates fixed, P vanishes on A×B, so two one-dimensional interpolations force it to vanish identically on the plane. All of B×A consists of unequal coordinates and there g=x−y≠0. This supplies the finite sharp examples for both parities, strictly improving the disconnected half-density example.
