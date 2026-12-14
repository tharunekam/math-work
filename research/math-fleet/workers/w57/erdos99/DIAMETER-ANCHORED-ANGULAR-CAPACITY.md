# Diameter-anchored angular capacity and exact paired-gap budgets

w57 generation-5 support, run w57-erdos99-20261205. Written geometry, not kernel checked or independently reviewed. Inputs: BOUNDARY-ANGULAR-QUANTIZATION.md, BOUNDARY-NORMAL-MEASURE-CUBIC-CHARGE.md and DIAMETER-COUNT.md. The result does not require global optimality until the final charge corollary.

Let A be a finite one-separated planar set of diameter D>0, with nondegenerate hull K. Write M for the length measure of its boundary, an atom at every outward normal with mass equal to total collinear edge length (including all subdivided original edges). Put Q=K-K, w(theta)=h_K(theta)+h_K(theta+pi), the width/support function of Q, and N=M+M shifted by pi, its boundary length measure. Then Q is centrally symmetric and contained in the radius-D disk. Let V be the full antipodally symmetric set of angles of original diameter displacement vectors. For each phi in V, Q contains D*u(phi), which is its unique support point at phi; thus w(phi)=D and w'(phi)=0. No atom of N occurs at phi.

## 1. Width-deficit local capacity, valid even away from actual diameters

For any angular center theta define delta=D-w(theta)>=0. For 0<r<=pi/4, the following finite inequality holds on the full angular circle:

    N([theta-r,theta+r]) <= 4*D*sin(r) + 2*delta*cos(2*r)/sin(r).       (1)

Proof: for 0<t<=pi/2 the distribution identity w''+w=N gives the exact central-difference formula

    w(theta+t)+w(theta-t)-2*cos(t)*w(theta)
       = integral_[theta-t,theta+t] sin(t-|s-theta|) dN(s).

For a polygon this follows by solving w''+w=0 between successive atoms, propagating the upward derivative jumps by the sine kernel. At theta itself the jump is w'_+ - w'_- = N({theta}), contributing exactly sin(t)*N({theta}); endpoint atoms contribute zero. This also proves the formula when the integration interval crosses the seam by unwrapping. Since w<=D, the left side is at most 2*D*(1-cos t)+2*delta*cos t. Set t=2r. On the inner closed arc the kernel is at least sin r, because its argument belongs to [r,2r] within [0,pi/2]. Outside the inner arc it is nonnegative. Divide by sin r and use 1-cos(2r)=2*sin(r)^2. This proves (1).

In particular for any actual diameter normal phi and 0<r<=pi/4,

    N([phi-r,phi+r]) <= 4 D sin r <= 4 D r.                         (2)

For arbitrarily many windows with actual diameter-normal centers and radii r_i<=pi/4, their union U has M(U)/D<=N(U)/D<=4 sum r_i. There is NO j/sqrt(D) error. More generally centers with width deficits delta_i cost at most 4 sum r_i + (2/D) sum delta_i/sin r_i. This is an anchored or near-width-saturated estimate, not an improvement to the unanchored general moving-window exponent. An arbitrary interval can be enlarged to one anchored at a diameter normal, if the extra angular distance is included in its radius.

## 2. Exact paired gap budgets and atom exclusion

Let phi_1,...,phi_k be the distinct diameter directions modulo pi, in cyclic order on the circumference-pi circle, and let g_i>0 be the successive gaps (sum g_i=pi). The pi-periodic measure N defines a measure on this quotient by restriction to one half-open period, equivalently half the pushforward. For any full gap I_i=(phi_i,phi_{i+1}) it satisfies the exact formula

    N(I_i) = integral_I_i w = D*g_i - integral_I_i (D-w).            (3)

Indeed integrate w''+w=N using the zero one-sided derivatives at the two endpoints. Because endpoints are not atoms the open and closed versions agree. N on the quotient equals the pushforward of M, so the left side is precisely the sum of original boundary segment lengths with normals in either of the two antipodal lifts of that gap. In particular that sum is <=D*g_i, and the total across gaps is P. More sharply it is >=2D*sin(g_i/2): the part of the Q boundary between the two exposed points D*u(phi_i) and D*u(phi_{i+1}) has this chord distance and perimeter N(I_i). This applies also to k=1, with the gap of length pi and opposite endpoints. Every gap contains at least one original boundary segment. Since each original segment has length>=1, the number in its two lifts is <=floor(D*g_i). These bounds use original sites and do not require any coherence assumption.

Independently let L=N({theta}) be the aggregate original side length at both antipodal normals theta. If positive, the corresponding face of Q is a segment of length L on the line x dot u(theta)=w(theta); since Q lies in the disk of radius D, necessarily L<=2 sqrt(D^2-w(theta)^2). Hence

    D-w(theta) >= L^2/(8D).
    L <= 2D*sin(dist(theta,V)).                                    (4)

For the first inequality use D+w<=2D and factor the difference of squares. For the second use w(theta)>=D*cos(dist(theta,V)) from an actual radius-D vertex and dist(theta,V)<=pi/2 by antipodal symmetry. Thus a side of length l>1+eta has normal at distance >arcsin((1+eta)/(2D)) from EVERY diameter direction. Equation (4) also excludes a long flat side from a small neighborhood even if arbitrarily many original collinear sites subdivide it.

## 3. Conditional global comparison consequences

Let C_D be the normalized positive cubic boundary-gap charge of BOUNDARY-GAP-CUBIC-CHARGE.md, a nonnegative submeasure of M/D. Under that note's periodic-core hypotheses and J=o(D), global optimality yields liminf mass(C_D)>=gamma-2*kappa*eta>0.0053 at eta=1/1000. Using (1), if all but normalized charge R_D lies in windows with centers theta_i, radii r_i<=pi/4 and width deficits delta_i, then

    gamma-2*kappa*eta+(1-J)/D
       <= R_D + 4 sum r_i + (2/D) sum delta_i/sin(r_i).             (5)

Thus if R_D=o(1), sum r_i=o(1) and sum delta_i/sin(r_i)=o(D), the hypotheses contradict genuine original global optimality. For actual diameter-normal centers the deficit term vanishes, even for j of order D; only the sum of radii matters. This does not require that all charge centers belong to a fixed angle set.

Alternatively if all but R_D of the charge lies in selected paired diameter gaps, with total quotient angular length a_D, equation (3) gives

    gamma-2*kappa*eta+(1-J)/D <= R_D + a_D
                          - (1/D) sum_selected integral_I (D-w).   (6)

In particular the paired gaps containing positive charge must have total angular length at least gamma-2*kappa*eta-o(1); each such gap has D*g_i>1+eta (its length budget must contain an original bad edge). These are genuine constraints on the simultaneous original diameter-normal spectrum and boundary defects, rather than on an unrelated reference orientation set.

The exact universal triangle remains open. Neither the native near-unit matching nor global optimality alone currently implies the concentration assumptions in (5) or a vanishing selected gap budget in (6). No claim of a new kernel proof, independent review, or exact-triangle transfer is made. The earlier angular normalization correction (j=o(sqrt(D)), not j=o(D), for arbitrary moving centers) is preserved. This note supplies a different, diameter-anchored finite bound with no additive window-count term.
