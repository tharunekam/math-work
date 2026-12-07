# Monochromatic vertical replicas: exact generic palette and rank-three rigidity
Research only; generation 59; input aadbd096b6cc2b7d35877ae472b6b22c29efba8f. This is a separate low-denominator family, not a root solution.

## Complete actual distance labels
Fix disjoint finite Gaussian-integer templates U,V of m points each, r>=2, complex multiplier z=X+iY. Use A={zu+i j:u in U,0<=j<r} and B={zv+i j:v in V,0<=j<r}. Require every transformed template column to have distinct real part (sufficient for 2mr distinct points). Set n=mr, D=U-V, E=D union -D. All labels (d,t), d in D, -(r-1)<=t<=r-1, are realized by actual mixed pairs, and squared distances are
  F(d,t)=|d|^2(X^2+Y^2)+2t(Im(d)X+Re(d)Y)+t^2.
No envelope count is substituted for the image of these labels.

For t=0 the polynomial identities are exactly equality of |d|^2; for t!=0 they are exactly (d,t)=(e,u) or (d,t)=(-e,-u), since the constant gives t^2=u^2, and the two linear coefficients give td=ue. Hence the number L of distinct coefficient vectors is
  L=|{|d|^2:d in D}|+(r-1)|E|.
For z outside a finite union of lines and circles (or empty zero sets) every distinct coefficient vector gives a distinct actual scalar, so K=L. Also |D|>=2m-1: choose a real linear functional injective on U,V,U-V, sort its values, and use the strictly increasing sequence of differences from smallest U/largest V to largest U/smallest V, increasing one of the two indices at a time. Therefore L>=1+(r-1)(2m-1)>=mr=n.

## A stronger obstruction over arbitrary real z
If dim_Q span{1,X,Y,X^2+Y^2}>=3, then K>=ceil(L/2)>=n/2, not just outside the exceptional curves.

Represent a label by the rational Hermitian rank-one PSD matrix
  H(d,t)=[[|d|^2, td],[t conjugate(d),t^2]].
This is the outer product of (d,t) with its conjugate transpose (t real). The coefficients in F are an invertible rational-linear encoding of H. Evaluation at z is a real-linear functional on these matrices with F(d,t)>0 by disjointness. On the rational coefficient vector space of dimension four, its kernel has dimension <=1 under the hypothesis. Any three distinct matrices of equal evaluated value therefore lie on one real line. One is a strict convex combination of the other two. If A,B are rank-one PSD and their strict convex combination C has rank one, then A,B have the same range: for a vector in ker C, the two nonnegative quadratic forms must both vanish, so ker C is contained in ker A and ker B, and all three kernels are the same one-dimensional space. Hence A and B are positive proportional, and equal strictly positive evaluations force A=B. Contradiction. Thus each actual fiber has at most two distinct coefficient matrices. (Labels with polynomial identity already counted once.)

Consequently any successful little-o construction in this family must eventually satisfy dim_Q span{1,X,Y,X^2+Y^2}<=2. This implies X,Y belong to one real number field of degree <=2. Indeed if both rational this is immediate. Otherwise choose alpha irrational among X,Y; write X=a+b alpha,Y=c+d alpha with rational coefficients and b^2+d^2>0. Since X^2+Y^2 belongs to the span of 1,alpha, a nonzero quadratic polynomial over Q vanishes at alpha. This is a necessary condition only. Rational and quadratic multipliers remain unrestricted by the rank-three argument.

## Direct split CRT with no reserved primes and denominator one
For any fixed U,V,r and B separated blocks, choose distinct p=1 mod 4 not dividing product_{d in D}|d|^2. Allocate at least one in each block to every (d,t) label; allocate extras arbitrarily. For each p choose a root s of -1 mod p and impose
  z d = -s t mod p, in the quotient i -> s.
This is a single solvable Gaussian congruence on z, since d invertible in that quotient. Pairwise coprime split ideals give one coset of g Z[i], |g|^2=P=product p. All mixed pairs are covered by a selected prime in every block, including different row offsets and different shells. There are no same-column mixed pairs because the entire column is monochromatic. Unlike the central-checkerboard construction, no prime is reserved for the row step, which is one, and all coordinates are integers in that normalization.

A generic z in this coset can be chosen of size O_{U,V,r}(sqrt P): start at a representative of size <=sqrt(P/2), then use a grid of integer shifts along g and ig. For every distinct coefficient-vector pair the nonzero equality polynomial has degree <=2, and each real-part column collision is a nonzero linear polynomial. On a grid of side M each has at most 2M zeros (elementary polynomial root count; or Schwartz-Zippel), so choose M greater than twice the number of constraints. All transformed points are distinct and the actual palette equals L. Integer coordinate height H=O_{U,V,r}(sqrt P+r). The complete squared-distance palette is primitive: for any d, the three realized shifts -1,0,1 have S(-1)+S(1)-2S(0)=2 and S(1)-S(0)=2 Im(zd)+1 odd. Their gcd is one. No assumptions about oddness of z or d are needed.

For fixed templates, r and number B, take [X^j,2X^j], j=1..B, X sufficiently large. PNT in arithmetic progressions supplies all required primes; only finitely many divide the template norm product. Include all eligible primes. Weighted sum log(p)/p tends to B log(2)/2, and H/P tends to zero. Then B may be increased by a diagonal choice of X. This is an iterated fixed-parameter construction, not uniform PNT. It achieves actual balanced primitive low-denominator configurations and full multiblock coverage but its generic palette is at least n. A genuine root improvement requires exceptional arithmetic collisions, not additional primes alone.

The forthcoming finite experiment tests actual integer multipliers and exceptional small rational/integer geometries, complete palettes including all mixed pairs. No kernel or independent human review is asserted.
