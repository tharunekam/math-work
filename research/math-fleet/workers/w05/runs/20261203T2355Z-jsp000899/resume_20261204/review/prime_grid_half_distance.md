# The half-distance bound from a large subset of a prime polygon

Let P be n planar points, no three on a line, with d positive global distances and q=floor(n/2). Fix any regular polygon of odd prime order p and write h for the exact number of its vertices belonging to P. No arithmetic or circle condition is imposed on the other points.

**Theorem (proper subset).** If 3≤h<p and h≥q, then d≥q. More quantitatively, if any noncentral point of P is not a polygon vertex, then
\[
d\ge \min(h-1,(p-1)/2)+\lceil h/2\rceil-1.
\]
When 3≤h≤p−2 this lower bound is at least h. For example, for 36 points, 18 arbitrary vertices chosen from any regular prime polygon with at least 23 vertices suffice; no conditions beyond general position are required on the other 18 points.

**Proof.** Normalize the polygon to the pth roots of unity. The set A of its h selected exponents has at least min(p,2h−1) differences by [Cauchy–Davenport](https://arxiv.org/abs/math/0308286). Pairing each nonzero difference with its negative gives at least L=min((p−1)/2,h−1) distinct positive chords.

Let an additional point X be neither a polygon vertex nor its center. By the [prime polygon trilateration theorem](../concurrent_review/prime_grid_trilateration.md), X has old polygon chords as spokes to at most two vertices of the *full* polygon. If all h sampled spokes are distinct, their union with the old sampled chords has at least L+h−2 members. If two spokes are equal, X is on the perpendicular bisector of their chord; this line through the center is an axis of the whole polygon. Reflection across it has exactly one fixed vertex on the full odd polygon. If two distinct old lengths occurred as spokes, the reflection orbits witnessing them would together contain at least three vertices, impossible. Thus at most one distinct old length occurs. Each spoke has multiplicity at most two among the h sampled vertices, by circle intersection at a noncentral point, so d≥L+ceil(h/2)−1. The distinct-spoke bound implies the same estimate for h≥3. When no such X exists, the circle-plus-center argument gives d≥q directly.

For h≤p−2, L≥floor(h/2)+1 for h≥3. For h=p−1 the displayed bound gives d≥h−1 when X exists. To see why even d=h−1 is harmless, every such X must be on the single axis through the omitted vertex. Indeed off an axis all h spokes are distinct. On any other axis the omitted vertex is one member of a pair, so the sampled vertices still realize (p+1)/2 different projections. Their union with the (p−1)/2 sampled chord lengths, with at most one overlap, has size at least p−1=h. If d≤h−1 the unique permissible axis has at most two sites of P altogether, including any center. Thus n≤h+2, and floor(n/2)≤h−1 since h=p−1≥4. This finishes the proper-subset case.

## A complete polygon for large primes

**Theorem (full polygon, p≥29).** If h=p≥29 and q≤p, then d≥q. Thus, for every prime p≥29, h≥q alone suffices, for proper samples as well as for a complete polygon (assuming h≥3).

Suppose instead d<q≤p. The quantitative bound for h=p gives d≥p−1 in the presence of a noncentral nongrid site; without such a site the circle-plus-center argument applies. Thus q=p, n∈{2p,2p+1}, and d=p−1. Each noncentral additional site must repeat a spoke and so is on a reflection axis. Each axis contains one polygon vertex and has space for at most one additional site. A center would preclude every other axial point. Hence n=2p, there is no center, and each of the p axes has exactly one additional site. Parameterize that site by a nonzero signed radius r times its unique grid vertex.

Put m=(p−1)/2, C={2−T_j:1≤j≤m}, and T_j=ζ^j+ζ^(−j), where ζ is a primitive pth root. The spokes from signed radius r have squared values S_r={1+r²−rT_j:0≤j≤m}, of size m+1. Exactly one of these values is in C: at most one by the reflection argument, and at least one since d=2m. Therefore every S_r contains the same m values outside C: all available fresh lengths.

Every two signed radii r,s have r²=s². Otherwise the shared m fresh lengths yield cyclotomic points on
\[
 r^2-s^2-r(X+X^{-1})+s(Y+Y^{-1})=0 .
\]
A pair of inverse choices on each coordinate gives four points per shared value, except when X=1 or Y=1. Since p is odd, these are the only self-inverse pth roots; each affected coordinate costs at most two points and occurs for at most one value. Different shared values give disjoint points, for at least 4m−4=2p−6 points. The Newton polygon has area two. By [Beukers–Smyth, §4.1](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf) it has at most 44 torsion points unless it contains a torsion translate of a one-dimensional subtorus. Substitution X=A t^u,Y=B t^v cannot vanish identically: if both exponents are nonzero the nonzero constant cannot cancel; if just one exponent is nonzero its two extreme terms cannot cancel. This contradicts 2p−6>44. When r and s have opposite signs and r²=s², their spoke sets are disjoint: the equality T_i=−T_j forces ζ^i=−ζ^j or −ζ^(−j), impossible at odd order. Thus all signed radii are equal to the same r.

There are now two full homothetic prime polygons, with internal squared lengths C and r²C. For r=1 the point sets would coincide. For r=−1 their union is a regular 2p-gon with p distances. Otherwise view the original ring as external pins to the second polygon, after scaling by 1/r. Its spoke set is the same S_r in the original units and intersects r²C in at most one length by the same prime-polygon argument. Both C and r²C have m elements, exactly one shared with S_r. The full palette outside S_r has only m−1 elements. Both rings therefore contain all m−1 such lengths. Each common internal length supplies four distinct torsion points on
\[
  2-2r^2-(X+X^{-1})+r^2(Y+Y^{-1})=0.
\]
Both root coordinates are nontrivial pth roots and each inverse pair has two members. The same area-two bound and nonzero constant imply 4(m−1)=2p−6≤44, again impossible. This proves the theorem.

This file proves a structured all-n result; it does not prove a large prime-polygon sample must exist in an arbitrary configuration. The full-polygon case for primes below 29 is not claimed by this file. No part of the geometric or number-theoretic argument is asserted to be Lean-verified here.
