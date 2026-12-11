# Sharp angular cap weights at original diameter terminals

2026-12-11 UTC; w57 generation 3. Written mathematics, not independently reviewed or fully Lean-verified. Strengthens the vertex-weight estimate in DISJOINT-CAP-WEIGHTED-COVER.md. It shows both how much the weighted cover can improve the exchange and an intrinsic limitation of that improvement.

Let x=(s,-h) be the actual outside blocker of a unit boundary edge a=(0,0), b=(1,0), with delta=sqrt(3)/2, sigma=pi/6-delta/2. Then 0<s<1, delta<=h<1 and both endpoint distances are at least one. Its cap area is c(h)=arccos(h)-h sqrt(1-h^2). Let phi be the smaller angle between a-x and b-x, so
    phi(s,h)=arctan(s/h)+arctan((1-s)/h).
We prove the angular charging inequality
    c(h) <= (3 sigma/pi) phi(s,h),                      (1)
strict if h>delta. At h=delta, endpoint separation forces s=1/2 and equality holds.

Put q=|s-1/2|. The nearest endpoint distance condition implies h^2-3/4>=q-q^2>=q/2, hence q<=2(h^2-delta^2)<=4(h-delta). On 0<=s<=1, delta<=h<=1,
    |partial_s phi|=|h/(h^2+s^2)-h/(h^2+(1-s)^2)|<=1/h,
    |partial_h phi|=s/(h^2+s^2)+(1-s)/(h^2+(1-s)^2)<=1/h.
The second bound uses 2hr<=h^2+r^2 separately for each numerator r. The mean-value theorem on a horizontal and a vertical segment starting at (1/2,delta) gives
    phi(s,h) >= pi/3 -(q+h-delta)/delta
               >= pi/3 -(5/delta)(h-delta).
Since delta>5/6 and pi>3, we have 5/delta<6<pi/(3(1-delta)). Consequently
    phi(s,h) >= (pi/3)(1-h)/(1-delta)
with strict inequality for h>delta. Convexity of c on [delta,1] gives c(h)<=sigma(1-h)/(1-delta), proving (1).

For a fixed blocker x, all endpoints of edges it blocks lie in the annulus of radii [1,sqrt(2)) about x. As proved in the disjoint-cap note, two distinct such endpoints have smaller angular difference at least arccos(3/4)>pi/6, while each blocked edge has endpoint angle <=pi/3. Its smaller angular arc therefore contains no other endpoint in its interior. The arcs of distinct blocked edges have disjoint interiors: each is a consecutive gap of the cyclic endpoint list (for a list of two endpoints there is at most one blocked edge). Thus their total angular length is <=2*pi. Summing (1) proves
    w_x=sum_{e:x_e=x} c_e <= 6 sigma,
strict if x blocks any edge and A is triangle-free. This improves the previous 8 sigma bound for arbitrary outside sites.

## Diameter-terminal saving bound

Suppose x is an original diameter terminal, with original partner y, |x-y|=D. For every endpoint a of a blocked edge, |a-y|<=D implies
    (a-x) dot (y-x) >= |a-x|^2/2.
Since |a-x|>=1, the angle from a-x to y-x has cosine >=1/(2D). Hence all the endpoint directions lie in an arc of length
    2 arccos(1/(2D)) = pi-2 arcsin(1/(2D)) < pi.
The smaller angular intervals of the blocked edges lie within this arc (an arc shorter than pi is geodesically convex on the circle), and their interiors remain disjoint. By (1),
    w_x <= 3 sigma -(6 sigma/pi) arcsin(1/(2D)) < 3 sigma.       (2)
In particular every vertex of a minimum weighted diameter cover has strictly positive cost bounded below by delta-3 sigma. A minimizing cover need not contain a nonterminal: every nonterminal in the residual diameter graph is isolated, and all vertex costs are positive by w_x<=6 sigma<delta. Here 6 sigma=pi-3 delta<delta using pi<22/7 and delta>6/7.

Let X=A minus R be the original sites outside a selected bounded unit-face union, tau the ordinary minimum size of its residual original diameter cover, and
    K_R = min_C sum_{x in C}(delta-w_x)
the new weighted cost. All nonisolated vertices of that graph are original diameter terminals. Consequently
    [delta-3 sigma+(6 sigma/pi) arcsin(1/(2D))] tau <= K_R <= delta tau.
The upper bound uses a minimum-cardinality cover. The lower bound holds also when tau=0. The basic limiting lower coefficient is delta-3 sigma=(5/2)delta-pi/2>0. Thus at most a fraction 3 sigma/delta of the usual cover cost can be saved solely by deleting actual cap blockers; this fraction is about 31.38 percent. A linear residual cover cannot be reduced to sublinear cost by cap savings alone. This is a limitation of the exact weighted-cover exchange, not a lower bound on all conceivable exchange costs.

All arguments refer to original positions; no new minimizer or exact original triangle is claimed. The previous weighted global replacement inequality remains valid with these improved bounds. The next obligation is to choose patches hitting enough original diameter pairs, use a compatible exterior deformation, or prove a separate positive lower bound on rhombic excess from genuine global optimality.
