# Simultaneous cap translations force deep directed unit-contact paths

2026-12-14 UTC. w57-erdos99-20261205 generation 5 bounded support, no ownership change. Written mathematics, not independently reviewed or Lean checked. Inputs: the kernel-accepted original triangle-free optimizer diameter multiplicity (run 47478956837), the full-cardinality pruning idea in PINNED-PRUNING-AND-ANCHOR-INJECTION.md, and ADJACENT-BOUNDARY-ATTACHMENTS.md. This is a new directed reachability restriction on the ORIGINAL configuration; the auxiliary perturbation is used solely to count surviving original edge labels.

## 1. Statement

Let A be an original triangle-free planar global diameter optimizer, n>=3, D>8, with one-separation. Write U for the original unit-contact graph and G for the original diameter graph. There is a set of at least ceil(D) original unordered diameter edges E* with this property:

For each oriented version (p,y) of an edge in E*, and EVERY unit vector v with (p-y) dot v >= 15D/16, there is a strictly v-decreasing path of original unit contacts starting at p and reaching a site z with

    (z-y) dot v < 7D/8.

In particular the path has strictly more than D/16 edges. In the exact chord direction v=(p-y)/D, the path has strictly more than D/8 edges. All sites before the first exit are in the cap (x-y) dot v >= 7D/8. Both orientations of every retained edge satisfy this condition, not just one. The two paths for the exact opposite chord directions, stopped at first cap exit, are disjoint when D>8 (their projections lie in disjoint end bands of thickness D/8+1).

By the classical planar diameter edge bound |E(G)|<=|V(G)| (Erdős, On sets of distances of n points, Amer. Math. Monthly 53 (1946), 248–250), applied to the endpoints of E*, at least ceil(D) distinct original boundary sites are endpoints of E*. Thus the statement gives a linear population of original sites with long directed contact paths, not merely one critical pair.

## 2. Small cap and a safe directed translation

For an ordered diameter pair (p,y), choose a unit v satisfying the angular condition above. Every x in A belongs to the disk of radius D centered at y. Define h(x)=(x-y) dot v and H={x in A : h(x)>=7D/8}. In perpendicular coordinates the cap satisfies 7D/8<=h<=D and |x_perp|<=sqrt(15)D/8. Thus any two points in H have squared distance at most D^2/64+4*15D^2/64=61D^2/64<D^2. In particular no diameter pair lies entirely in H.

Orient each original unit edge from larger h to smaller h; omit equal-projection edges. Let C be the set of sites reachable from p by these directed edges, including p. If C subset H, define the velocity w(x)=-v for x in C and 0 otherwise.

For each original unit edge crossing C, with x in C and z not in C, reachability gives h(z)>=h(x), so

    (x-z) dot (w(x)-w(z))=h(z)-h(x)>=0.

Unit edges inside or outside have zero relative velocity. The exact squared-length identity at step t is |x-z|^2 + 2t (x-z) dot (w(x)-w(z)) + t^2 |w(x)-w(z)|^2. Thus ALL original unit distances stay at least one under this velocity, even at a zero first derivative.

For each original diameter edge crossing C, its other endpoint z is outside H (H has diameter strictly less than D), and h(z)<7D/8<=h(x). The derivative is strictly negative. Every diameter edge not crossing C has identical endpoint velocities, not just a zero first derivative. The selected chord py crosses C: h(y)=0. So this velocity strictly decreases the selected original diameter edge and never increases another diameter edge for sufficiently small t.

## 3. Simultaneous deletion, including all directions

Call an original unordered diameter edge removable if EITHER orientation admits SOME v in the above angular cone with C subset H. There are finitely many diameter edges, even though v ranges over a continuum. For each removable edge choose one witnessing orientation and direction, and sum the corresponding velocity fields over those finitely many choices.

Each summand has nonnegative unit-distance first derivative, hence so does the sum. Each summand has nonpositive diameter-distance first derivative; for any diameter edge where a summand has derivative zero, the relative velocity is exactly zero. Therefore every diameter edge touched by at least one selected cap has strictly negative derivative for the sum, and all other diameter edges have identically zero relative velocity. No uncontrolled second-order growth occurs on these latter edges.

For sufficiently small positive t, apply the summed velocity linearly to all original sites. The finitely many original nonunit distances retain strict >1, and all original nondiameter distances retain strict <D by continuity. The exact quadratic identity preserves every original unit distance at least one. Original nonunit distances remain nonunit, so no exact unit triangle is created; all sites remain distinct. Touched original diameter edges become strictly shorter, and untouched ones stay exactly D. The new set has precisely n points. If its diameter were <D, global optimality would be contradicted (scale down by its minimum pairwise distance if >1). Likewise a minimum distance >1 is impossible even if its diameter equals D, by scaling down. Hence it is a genuine same-cardinality triangle-free global optimizer of diameter D.

Apply the verified original-optimizer chord multiplicity theorem to THIS auxiliary optimizer. Its >=ceil(D) diameter edges are untouched original edge labels, and none is removable. Take these labels as E*. For every orientation and every v allowed in the statement, the corresponding original reachability set cannot be contained in H; otherwise the edge was removable and necessarily shortened. A directed path to an exit exists by definition of reachability. Each step has projection drop at most one and positive; the net drop exceeds D/16, or D/8 in the exact chord direction. This proves the original-label statement. No property of the new unit graph is used and no inference from a replacement triangle to the original is made.

## 4. Consequence for short alternating boundary components

Use the original allowed inward attachment graph of ADJACENT-BOUNDARY-ATTACHMENTS.md. A connected component with s sites has Euclidean distance at most s-1 from any chosen member, by its unit edges. If an endpoint p of E* lies in a component with s-1<=D/8, then for its exact chord direction all component sites lie in H. The forced directed original contact path must therefore leave this component by a strictly inward-projection unit edge. In particular a short alternating component containing such a terminal cannot be a complete isolated unit component. More generally it cannot have all its external unit contacts weakly outward relative to that chord. This is a necessary external-contact condition, not a claim that the outgoing contact is automatically to a strictly interior site.

Independent disjoint-prefix corollary: fix an integer r>=1 with r<=D/16. For each of the >=ceil(D) retained endpoints, choose one of its retained chords and take the first r edges of its exact-direction escape path. These r+1 distinct original sites lie within distance r of their starting endpoint. Select endpoints greedily with mutual distance >2r. Every selection eliminates at most (4r+1)^2 candidate endpoints by the disjoint open radius-1/2 disk area bound, since all excluded centers lie within distance 2r. Thus at least ceil(ceil(D)/(4r+1)^2) mutually site-disjoint directed original unit paths of r edges exist. This last estimate does not require an unproved packing improvement along the boundary. These paths need not follow any one common direction.

## 5. Limits and next obligation

This does not prove the unrestricted exact triangle statement, nor a strict diameter shortening of an actual hypothetical optimizer. It gives an unconditional necessary long directed contact condition from global optimality and the verified many-diameter theorem; it does not assume approximate lattice coherence. It does not rule out long monotone chains, nor imply that the paths meet the earlier high-denominator matching in any prescribed way. A next step is to combine the all-directions escape cone with the original two-row angular budget to bound the number of viable outgoing contacts or force a simultaneous contraction at deeper layers. The geometric theorem and the perturbation argument are written mathematics only; no kernel acceptance claimed.
