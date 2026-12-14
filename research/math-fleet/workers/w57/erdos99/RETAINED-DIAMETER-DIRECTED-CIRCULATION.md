# Retained diameter edges admit mixed directed cycles in every projection

2026-12-14 UTC; w57-erdos99-20261205 generation 5 bounded support. Written mathematics, not kernel checked or independently reviewed. Strengthens DIRECTIONAL-CAP-ESCAPE.md (f7c5ddca26c5b7698cab55d6381244233dc50bb1). Only external mathematical input is the previously kernel-accepted original-optimizer many-diameter theorem (47478956837).

## Theorem

Let A be a finite original triangle-free one-separated global minimum-diameter configuration, n >= 3, D > 1. Let U be its original unit graph and G its original diameter graph. There is one subset K of G, with at least ceil(D) edges, simultaneously satisfying the following for EVERY unit projection direction v.

Make a directed mixed graph on the original sites: each original unit edge with unequal projections points strictly downhill; each K diameter edge points uphill, with both arcs if projections are equal. Then every K diameter arc lies on a directed cycle. In particular for a diameter pair (p,y) in K with h(p)>h(y), where h(x)=x dot v, there is a simple directed path from p to y using descending unit arcs and ascending (possibly level) K diameter arcs, followed by the diameter arc y -> p to close the cycle. No original unit edge with equal projections is needed.

This is one K valid for all directions, not a selection of new minimizers depending on v. Both the unit and diameter arcs are labels of original distances.

## Proof: finite hereditary deletion with hierarchical positive weights

For any current subset H of G, call an edge py of H deletable if there are an orientation and v with h(p)>h(y) for which y is not reachable from p in the mixed graph using U and H. Let C be the reachable set from p (including p). It is closed under descending unit arcs AND nondecreasing H diameter arcs.

Define a site velocity w(x)=-v on C and 0 off C. For a unit edge xz crossing C with x in C, closure gives h(z)>=h(x); consequently (x-z) dot (w(x)-w(z))=h(z)-h(x)>=0. Every noncrossing unit edge has zero relative velocity. For an H diameter edge crossing C, closure gives h(z)<h(x), so the analogous derivative is strictly negative. Every noncrossing H diameter edge has EXACTLY zero relative velocity. The selected py crosses C. Remove ALL crossing H diameter edges from H.

Start H=G and repeat as long as a deletable edge exists. At each stage pick just one witness, despite the continuum of possible v. At least one edge is removed, so this terminates after at most |G| stages with a subset K. Let w_i be the chosen velocities. Inductively build W as their positive weighted sum. Initially W=0. On previously removed edges the derivative under W is strictly negative; on current H edges the relative W velocity is identically zero. Add epsilon*w_i with epsilon>0 sufficiently small to preserve the strict negatives on the finitely many previously removed edges. Such epsilon exists regardless of the signs of the new derivatives there. Newly removed edges then have strictly negative derivative; every remaining H edge retains exactly equal endpoint velocities. Each original unit derivative is nonnegative throughout, since positive combinations preserve those inequalities.

Apply x -> x+t W(x) for sufficiently small t>0. For each original pair the squared length equals its old squared length plus 2t times the derivative above plus t^2 times the squared relative velocity. Original unit distances stay >=1. Original nonunit distances remain >1 and original nondiameter distances remain <D by finiteness and continuity. Removed diameter edges become strictly shorter than D, and K edges stay exactly D. Distinctness, cardinality, and triangle-freeness are preserved. Global optimality forces diameter D (otherwise scaling by the minimum separation if necessary yields a smaller admissible diameter). The same scaling argument forces minimum separation exactly 1. Thus the auxiliary configuration is a genuine triangle-free global optimizer with diameter-edge labels exactly K. Its many-diameter theorem gives |K|>=ceil(D).

Termination means the indicated downhill-to-uphill mixed return path exists for every orientation and v with positive chord projection. A shortest such path is simple; appending y -> p closes a directed simple cycle. Equal-projection diameter arcs have their reverse as a two-arc cycle. This proves the theorem. The construction does not require an actual descent to be possible for the original optimizer; it is a necessary condition derived by removing only removable labels.

## Consequence 1: terminal-to-terminal directed unit path, sharper cap

Take py in K, oriented so a=(p-y) dot v > sqrt(3)*D/2. Along the simple mixed path p -> y, stop just before its first diameter arc x -> z, or at y if there is no such arc. The prefix consists ONLY of original strictly descending unit arcs. Its last site x is an endpoint of a retained K chord. If there is a first diameter arc, h(z)>=h(x). Translate the projection origin to y. All original sites are at distance <=D from y; the parallelogram identity gives

    4 |(x+z)/2-y|^2 + |x-z|^2 = 2 |x-y|^2 + 2 |z-y|^2 <= 4 D^2.

Since |x-z|=D, the midpoint has norm relative to y <=sqrt(3)*D/2. Its projection is >=(x-y) dot v. Thus (x-y) dot v<=sqrt(3)*D/2. The same bound holds if x=y. In either case x!=p and the prefix has at least ceil(a - sqrt(3)*D/2) unit edges, since each projection drop is at most one. For exact chord direction this is ceil((1-sqrt(3)/2)*D). In fact the allowed open cone has half-angle 30 degrees, with bound D*(cos(alpha)-sqrt(3)/2). Unlike the earlier cap escape, the path ends at another RETAINED diameter terminal, not merely at an arbitrary site beyond a cap. The prefix might pass other terminals first; no claim of terminal-free interiors.

For exact chord direction the mixed simple cycle through the ascending chord has at least ceil(D) descending unit edges: sum of descending projections equals the sum of ascending diameter projections, which includes D. More generally at least ceil(a) unit edges for positive a. Other diameter arcs can only increase this projection demand.

## Consequence 2: finite integer directional circulation

Choose a generic v (avoid the finitely many directions perpendicular to any original unit or diameter vector). Let k=|K|. For each of the k ascending diameter arcs choose one simple directed cycle containing it. Add the incidence vectors of the chosen cycles. This produces nonnegative INTEGER multiplicities c_e on descending original unit arcs and b_f on ascending retained diameter arcs, with 0<=c_e<=k and 1<=b_f<=k. At each original site incoming and outgoing multiplicity agree. Summing vectors around the cycles gives the exact two-dimensional identity

    sum_{e in U} c_e (tail(e)-head(e))
      = sum_{f in K} b_f (head(f)-tail(f)).

All summands on both sides have strictly positive projection along v when their coefficient is positive. In particular sum c_e >= sum_{f in K} b_f |v dot f| >= sum_{f in K} |v dot f|. This is a directed graph circulation, not an equilibrium stress (no claim of central-force balance). The coefficients depend on v; K does not. By averaging |v dot f| over all directions, there exists a generic v with sum c_e >= 2kD/pi (or arbitrarily close to this bound; if the continuous sum is nonconstant its maximum exceeds its mean, hence one can choose a generic v attaining at least the mean). This is weighted unit incidence, NOT a lower bound of that magnitude on distinct unit edges. The same K supplies terminal-return paths and these exact integer vector identities, an interface for future direction-spectrum or separator arguments.

## Scope

The construction is independent of periodic lattice coherence, approximate triangle counts and boundary regularity. It does not contradict the known near-unit nonunit matching, does not prove a shortening of an actual optimizer, and does not establish the exact root. A future step would control the repeated unit arcs or incompatible circulations across projection directions, using the original planar triangle-free contact graph or quantitative near-unit witnesses. No new native Lean result is claimed.
