# Exponential copy requirements for prescribed odd-square loads

Let an odd signing assign a sign to each cube edge whose product on every square is −1. Its positive edges form a graph with one or three edges on every square. For a target signed edge field μ, an exact realization by q signings means that their average sign equals μ on each individual physical edge.

## A directionally balanced boundary point

For every m ≥ 2 put n = 2m+1 and N = 2^m. There is a field μ on Q_n with entries in {−1,0,1} whose directional average is zero on every axis. It belongs to the convex hull of odd signings. Its minimum positive realization size is exactly N. At every q divisible by four its edge counts c_e=q(1+μ_e)/2 are integers and their sum on every geometric square is congruent to q modulo two. Thus the lattice test and balanced directional means alone permit an exponential minimum. This concerns prescribed physical counts. A problem allowing a fresh choice of source isometries has different quantifiers.

Write vertices (a,b,s) with two m-bit words and one selector bit. The label L is a in layer zero and b in layer one. For each word u its label class is connected: the cube (u,*,0) and the cube (*,u,1) are joined at (u,u). Each pair of distinct labels u,v has a crossing selector edge at (u,v). These classes give an explicit model of a complete graph on N vertices as a cube minor.

Fix an odd signing σ. Whenever two endpoints have the same label prescribe μ_e=σ_e. Otherwise prescribe μ_e=0. To balance every direction, choose σ along each axis i as a parity of the bits indexed by its out-neighbors in a tournament. The two derivatives on each pair of axes sum to one. On the 2m horizontal axes choose a tournament containing a directed Hamilton cycle, so every row depends on another horizontal bit. Give the selector exactly the first a-axis as its out-neighbor. For every horizontal direction, same-label edges are precisely those in one entire layer. The relevant nonconstant horizontal character averages to zero there. On a same-label selector edge the sign is the first bit character of a=b, which also has mean zero. Cross-label edges have value zero. This proves exact directional balance.

Any odd signing equals σ times g(x)g(y), for vertex signs g: the ratio has product one on every square, and swapping adjacent coordinate steps and canceling repeated steps proves path independence. For q signings an edge prescribed ±σ_e forces the corresponding equality or opposition of the endpoint sign columns, coordinate by coordinate. Our same-label edges all prescribe +σ_e. Thus every connected class has a single codeword in {−1,1}^q. Different codewords are orthogonal since their labels have a crossing edge of target zero. There are N such words, so q≥N. Conversely take the N cube characters of the m-bit label and use g_t(x)=(−1)^{t·L(x)}. They attain the target on every edge by character orthogonality. Repetition of this ensemble works at each positive multiple of N.

## Stability under changes of the target

Suppose a q-ensemble of odd signings has error at most η in average sign on every edge of this target. Inside a class adjacent codewords then have relative Hamming distance at most η/2. Use (u,u,0) as the representative of u. Each endpoint of the chosen crossing edge at (u,v) is within m+1 steps in its own class of its representative. The absolute normalized inner product of the representative codewords is therefore at most ε=(2m+3)η. Taking trace and squared trace of their normalized Gram matrix gives

$$q\geq\frac{N}{1+(N-1)\varepsilon^2}.$$

More generally the degree-d symmetric tensor powers of the N unit vectors give

$$\binom{q+d-1}{d}\geq\frac{N}{1+(N-1)\varepsilon^{2d}}\qquad(d\geq1).$$

These tests also apply to the explicit interior segment (1−η)μ, which lies inside the odd-signing hull for 0<η<1. The origin is an interior point: under independent fair vertex signs all distinct edge characters have covariance zero and unit diagonal, so a nonzero linear functional takes both positive and negative values. In particular, uniform signed accuracy O(2^{−m/2}/m) still requires a positive fraction of 2^m slots. For any fixed η>0 the displayed bound can be trivial in high dimension. No claim of an exponential lower bound at fixed interior depth is made.

The accompanying replay constructs the actual prescribed fields and Walsh ensembles for m=2 through 6. It checks every directional sum, square parity, prescribed edge mean, class connection and crossing, and all codeword inner products, together with the four-slot congruence test. The graph used for the lower bound may be fractionally realized by independent label signs without any count constraint. The result supplies a boundary contrast to the interior theorem in `integer_odd_star_realization.md`.
