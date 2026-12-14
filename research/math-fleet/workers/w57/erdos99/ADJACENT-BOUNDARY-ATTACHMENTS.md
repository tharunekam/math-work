# Consecutive boundary attachments and full alternating-component witnesses

2026-12-14 UTC. w57-erdos99-20261205 generation 5 bounded support, based on 6c042d7690e3bea058627eb6d68f977140f98886. Written mathematics only; not independently reviewed or Lean verified. No ownership transfer. Inputs: BOUNDARY-ATTACHMENT-PATH-DECOMPOSITION.md (eeca0fc6), BOUNDARY-NORMAL-MEASURE-CUBIC-CHARGE.md (1d308558), ROBUST-BOUNDARY-SPOKE-BUDGET.md (d9463f1).

## 1. Local geometric lemma: shared interior unit contacts are consecutive

Let A be a finite one-separated planar set with nondegenerate convex hull K. List ALL its original boundary sites cyclically, including collinear subdivisions. Suppose p0,p1 are distinct original boundary sites at distance exactly one from the same distinct original strictly interior site q. Suppose supporting unit normals n0,n1 at p0,p1 satisfy |n0-n1|<1/50. Then p0,p1 are consecutive in the original boundary list.

Proof. Translate p0 to zero, take the vertical unit vector n0, and orient the horizontal axis so p1=(a,-b), a>=0. The supporting inequalities at both endpoints give
    0<=b=n0 dot (p0-p1)
        <=(n0-n1) dot (p0-p1)< (1/50)*2=1/25.
Here |p0-p1|<=2 by the common unit contact, and |p0-p1|>=1. Thus a>0 and a<=2. The whole hull lies at height <=0. Both endpoints are on the upper envelope of the hull: for p1 this follows because n1 has strictly positive vertical coordinate, and for p0 because its height is zero. On x in [0,a], the upper envelope f(x) satisfies
    -b*x/a <= f(x) <=0
by the chord inclusion and the supporting plane at p0. Its graph is the connected upper polygonal boundary arc from p0 to p1, including endpoints. Vertical sides at the two endpoints do not add sites to this arc.

Suppose an original site z=(x,f(x)) lies strictly between p0,p1 on this arc. Its vertical differences from each endpoint have magnitude at most b<1/25. One-separation from both yields x>0.99 and a-x>0.99. In particular a>1.98 and |x-a/2|<0.01. Let M=(p0+p1)/2; then |z-M|<0.05 because the vertical difference is at most 1/25. As both distances from q to the endpoints are 1, the perpendicular-bisector identity gives
    |q-M|^2=1-|p0-p1|^2/4 <= 1-a^2/4 < 1-0.99^2 < 0.15^2.
Hence |z-q|<0.20<1. Since q is strictly interior and z is on the boundary, they are distinct, a contradiction. Thus no intervening boundary site exists on the upper arc. This proves the lemma. No optimality or triangle-freeness is used in this local lemma.

## 2. Consecutiveness in sufficiently large ORIGINAL global optimizers

For D>=10^12, the support estimate used in section 1 of BOUNDARY-ATTACHMENT-PATH-DECOMPOSITION.md gives |n-e|^2 <= 48/sqrt(D)+4/D < 1/10000 for every supporting unit normal at every unit boundary neighbor of a fixed interior site q, where e=q/|q| after the prescribed centering. Thus any two such normals differ by less than 1/50. The local lemma applies. Together with the preceding degree theorem, every original interior site with two original unit boundary neighbors attaches to an actual consecutive boundary segment, never to a nonconsecutive pair. This is a restriction from true global optimality, with no triangle-freeness or lattice hypothesis.

## 3. Full alternating graph, not just selected deficient components

Use the good boundary vertices, near-unit cutoff eta<=1/100 and arbitrary allowed original inward contacts of BOUNDARY-ATTACHMENT-PATH-DECOMPOSITION.md. Assume triangle-freeness and D>=10^12. Form the full bipartite attachment graph (all allowed contacts, no isolated vertices). Each degree is at most two, so its components are paths or even cycles. A right vertex of degree two now ALWAYS joins consecutive original boundary vertices, by section 2. The shared pair is a good boundary edge, of length L in (1,1+eta]. For a left vertex of degree two, the two interior neighbors likewise have distance in (1,1+eta] by section 2 of the preceding note. In either case the three original sites centered at that degree-two vertex form a triangle with sides 1,1,L.

The minimum collision count C of the preceding note is now exactly the maximum matching deficiency H_def: every deficient path is of the relevant type (F=H_def). This needs no restriction on the reference phase beyond the definition of allowed contacts. A cycle necessarily runs around the entire original boundary. Indeed project each of its right vertices to the consecutive edge joining its two boundary neighbors. There cannot be two different interior sites sharing the same two boundary neighbors: the two unit-circle intersection points lie on opposite sides of the edge line (or coincide), and only the strictly inward one can belong to the hull interior. Consequently the projected cycle is a simple cycle in the original boundary cycle, and must be the entire cycle.

More importantly, EVERY path or cycle component with v>=3 vertices, not only the deficient ones, supplies floor(v/3) disjoint original almost-unit triangles. List the vertices in path order (or cut the cycle at any vertex and list once), divide into blocks of three, and use the preceding degree-two-center observation. Since the graph components are disjoint, summing gives at least
    sum_components floor(v/3) >= V_nontrivial/5
disjoint original triangles, where V_nontrivial is the total number of sites in components having at least three vertices. The inequality floor(v/3)>=v/5 follows for v=3,4,5 directly, and for v>=6 by writing v=3k+r (k>=2, r<=2), so 5k>=3k+r. Components of size 2 are isolated attachment edges. Every triangle in the extraction has a nonunit side whose squared distance excludes every clearing denominator q<1/(2eta+eta^2) when eta>0, by the positive-integer gap argument. With eta=8/D this is the known threshold D^2/(16D+64). No disjointness from the bulk matching is claimed.

In particular, the boundary attachment graph has a rigorous structure dichotomy: if it does not supply at least T such disjoint triangles, fewer than 5T of its vertices lie in nontrivial components, so all remaining allowed attachment vertices occur in isolated matching edges. This includes the case of full attachment matching but many balanced paths/cycles, which was invisible to the deficiency bound. If eta=0, all components are necessarily isolated edges, since the degree-two triples would be exact triangles.

## 4. Angular cost of a connected two-row path

For any internal boundary vertex p_i of an alternating path (i.e. adjacent in the component to the two shared interior neighbors q_(i-1),q_i), let t_(i-1),t_i be the incoming and outgoing tangent angles, theta_i=t_i-t_(i-1)>=0, and L_(i-1),L_i the adjacent boundary lengths. The shared interior neighbors are the inward intersections of the two unit circles about the respective consecutive boundary sites. Put alpha_j=acos(L_j/2); their spoke directions relative to the lifted tangents are t_(i-1)+pi-alpha_(i-1) and t_i+alpha_i. Their signed angular difference is
    beta=pi-alpha_(i-1)-alpha_i-theta_i.
Because p_i is good, the previous spoke interval gives theta_i<=pi-2 acos((1+eta)/2), and beta>=2 acos((1+eta)/2)-2pi/3 > -pi/3 (using eta<=.01 and alpha_j<=pi/3). Also beta<=pi. One-separation and triangle-freeness of the two unit neighbors require |beta|>pi/3, hence beta>pi/3. Therefore
    theta_i < 2pi/3-alpha_(i-1)-alpha_i
             <= (3/5)*((L_(i-1)-1)+(L_i-1)).
The last inequality follows from the derivative of acos(L/2), of absolute value 1/sqrt(4-L^2)<3/5 on [1,1.01]. Summing over internal boundary vertices of the path shows their total turn is bounded by (6/5) times its boundary-segment length excess (each edge is counted at most twice). For a full alternating cycle it follows that E=P-b>5pi/3. For eta=8/D, the exterior turn at each internal boundary vertex of a two-row path is <(12/5)*4/D = 9.6/D (equivalently (3/5)*(16/D)). This is a quantitative localization of the angle budget, independent of any reference lattice.

## Limits

The only genuinely global input is the inherited original support-function shape estimate. The new local adjacency lemma, the graph extraction and the angle calculation are ordinary written mathematics, not native Lean theorems. These results neither imply all optimizers have the good attachment structure nor rule out an extensive collection of near-unit triangles. No exact root proof, new minimizer claim, strict shortening, independent review or checker result is asserted. The next exchange problem is to exploit the fact that alternating attachment components now lie on contiguous boundary runs and that the internal turns are paid by the actual local length excess; external original contacts still have to be respected.
