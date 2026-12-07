# Arbitrary sparse masks and a determinant test for exceptional collision circles
Research only; continuation of MONOCHROMATIC-REPLICAS.md.

## Arbitrary rational rows, no complete replicas needed

Let A0,B0 be arbitrary disjoint finite formal masks in Q(i) x Q, each of size n. Map (u,t) to z u+i t, where dim_Q span{1,Re z,Im z,|z|^2}>=3. The map is injective: a nontrivial formal difference d,t mapping to zero would give d!=0 and z=-i t/d in Q(i), contrary to rank>=3. (If d=0 then t=0.) Assume the union uses at least two different rational row levels. Then K>=n/4 for the actual complete cross-distance palette, irrespective of shape, aspect ratio, density, denominators, or repeated column values. With rank four, K>=n/2.

Proof: let l<h be the smallest and largest row levels in the union. Some pin at one of those extreme rows sees at most n/2 opposite points in its own row. Indeed, if an extreme row is monochromatic, take its pin. If both extremes contain both colors, the two opposite-color occupancies at the two rows sum to at most n, so choose the smaller. The same argument also handles one shared and one monochromatic extreme. Hence at least n/2 opposite points have nonzero row difference t, and those differences all have the same sign. For that pin, the coefficient matrix H(d,t) uniquely determines the opposite point: the entry t^2 determines t including its sign, then td determines d. The rank-three argument of MONOCHROMATIC-REPLICAS.md says every equal positive actual distance contains at most two distinct H, giving K>=n/4. At rank four the rational coefficient evaluation is injective and K>=n/2. If all points lie at the same formal row, the construction is merely a similarity of the original rational template, so this argument is not applicable. This is an actual pinned palette lower bound for arbitrary sparse rational masks, not an envelope or a statement about all planar sets.

## The determinant test

For two labels d,e in Q(i), t,u in Q,
  det(H(d,t)-H(e,u)) = -|u d-t e|^2.
This follows by expanding (|d|^2-|e|^2)(t^2-u^2)-|td-ue|^2.
If the determinant vanishes, the two complex vectors (d,t),(e,u) are dependent. Their positive nonzero rank-one matrices are proportional; equal positive actual evaluations then make the matrices identical. Thus a genuine collision of distinct coefficient matrices has strictly negative difference determinant.

At rank three there is exactly one rational relation on the four coefficients, represented by a nonzero rational Hermitian matrix R. For a genuine collision H-H'=kR with nonzero rational k. Hence -det R=|u d-t e|^2/k^2 is a strictly positive sum of two rational squares. If this fails, there are no genuine collisions and K equals the full coefficient palette. This is a necessary norm condition, not a sufficiency claim.

In particular suppose z lies on a rational-centered circle
  |z|^2 + 2 A Re z + 2 B Im z + C = 0
with rational A,B,C, and rank three. Under the evaluation encoding of the main proof, the relation matrix has upper-left 1, lower-right C and off-diagonal B+i A (interchanging/sign-changing conventions has no effect on its norm). Thus -det R=A^2+B^2-C is the squared radius. If this rational radius is not a sum of two rational squares (e.g. 3), evaluation is injective on the distinct coefficient vectors. This includes irrational points with high algebraic degree on a circle which itself has no rational point. For example z=(1/sqrt(2))+i sqrt(5/2) has squared norm 3 and rank exactly three: 1,sqrt(2),sqrt(10) are rationally independent. Since 3 is not a rational sum of two squares (reduce a^2+b^2=3c^2 modulo 3 and descend), K=L for every finite rational template and rational row set, regardless of their growth.

The factor two in the rank-three matrix fiber bound is sharp. At z=sqrt(2)+i sqrt(3) the evaluation coefficients are 1,sqrt(2),sqrt(3) independent and |z|^2=5. The labels d=5+10i,t=5 and e=1+2i,u=25 give exactly equal squared distances:
  5|d|^2+t^2=650=5|e|^2+u^2, and td=ue=25+50i.
Their matrices are distinct. Both t,u positive, and the points are distinct because z not in Q(i). This is a genuine positive two-element pinned collision, not merely a congruence. It can occur in a balanced full-replica configuration by including these differences in its template and enough rows.

No asymptotic improvement is established. Rational or quadratic multipliers, rank-two relations and arbitrary same-row rational templates remain open.
