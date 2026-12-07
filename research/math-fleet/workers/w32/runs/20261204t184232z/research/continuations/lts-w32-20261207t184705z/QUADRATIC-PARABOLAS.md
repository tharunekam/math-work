# Rank-two quadratic multiplier: actual parabola intersections
Research only. Prior checkpoint f282fc9f954f6c64ccb3835f9c93f3e7b30298f3. Generation 60.

Let D>0 be a nonsquare positive integer, z=a+b sqrt(D), with a,b in Q(i), b nonzero. Formal points (v,j) in Q(i) x Q map to z v+i j. This map is injective because equality would force z in Q(i) unless v differences and j differences both vanish. Write a/b=lambda+i mu, lambda,mu rational.

For one pin, a column difference d has b d=x+i y, with x,y rational. Put X=lambda x-mu y, Y=mu x+lambda y. For row difference t, the exact squared distance is R+sqrt(D) I, where
  R=(t+Y)^2+X^2+D(x^2+y^2),
  I=2y(t+Y)+2Xx.
These coefficients are unique since sqrt(D) is irrational. For y != 0, the label lies on the parabola
  R=(I-2Xx)^2/(4y^2)+C,   C=X^2+D(x^2+y^2).
The map t -> I is injective. Thus each column gives at most one point at any label. Distinct parabolas intersect at at most two labels by subtracting their quadratic polynomials, without any bound on coordinate heights or denominators.

Identical parabolas require identical y^2, Xx and C by comparing coefficients. The identity
  C-2 lambda Xx=(D-lambda^2)x^2+(D+mu^2)y^2
and D != lambda^2 give identical x^2. There are therefore at most four distinct columns per identical parabola. If mu != 0, equality of Xx=lambda x^2-mu xy also fixes xy, so at most two columns. This argument does not require all points in a column to occupy the same row levels.

Let M be the number of distinct opposite columns with y != 0 at the pin, N their total number of opposite points, and c=4 (or c=2 when mu !=0). Let groups of coincident parabolas have k_g columns and N_g points. For the actual pinned multiplicities f_g(label), sum f_g=N_g, each f_g<=k_g<=c, and sum f_g^2<=c N_g. For distinct groups, sum f_g f_h<=2 k_g k_h because there are at most two intersection labels. Hence the ordered collision energy E of all N points satisfies
  E <= c N+2(M^2-sum_g k_g^2) <= c N+2M(M-1).
Cauchy-Schwarz, applied to the actual label image, gives
  K >= N^2/(c N+2M(M-1)).
No analytic norm envelope is used. Here K is also a lower bound for the complete mixed palette. (Equivalently the complete palette is at least this quantity.) The bound holds for arbitrary sparse rational formal masks and arbitrary common quadratic multiplier.

For full vertical replicas with m distinct template columns per color and r rows per column, n=mr. If the union of templates has two different Im(b v) levels, an extreme pin sees at least m/2 opposite columns of different level: if an extreme is monochromatic, it sees all opposite columns off its level, otherwise pick one of the two extreme levels with smaller opposite occupancy. Thus M>=m/2 and N=Mr>=n/2, so
  K >= n/[2(c+2m/r)].
For m/r bounded this excludes a balanced little-o construction uniformly in the quadratic field, coefficients, denominators and height. More generally if m/r=o(sqrt(log n)), the bound is asymptotically larger than n/sqrt(log n). If m/r=O(sqrt(log n)) it excludes little-o as well.

If the union occupies one Im(b v) level, every mixed difference has y=0. Then I=2 lambda x^2. For lambda !=0 a fixed label determines x up to sign and then t+Y up to sign, so a pin has at most four opposite points of that label (including arbitrary row masks). K>=n/4. When lambda=0, all distances are rational, R=D x^2+(t+mu x)^2. The latter is an ordinary rational positive definite binary quadratic metric; it is not excluded by this theorem. Same-row rational templates and rational z likewise remain separate. No claim about unrestricted planar masks.

Independent review targets: coefficient identity, exact intersection upper bound including equal leading coefficients, identical-parabola multiplicity, ordered energy factor two, arbitrary mask and extreme-level argument, actual mixed-pair enumeration. The rank-two result closes the comparable-aspect-ratio case left by the previous rank-three result, except the stated rational-metric degeneration. It is not a proof of the balanced root.
