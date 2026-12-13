# Generic-phase arbitrary-mask energy bound

Research only. Complement to EISENSTEIN-LIFTS.md; no claim in the exceptional-phase regime.

At generic phases chosen to separate fingerprints of ALL words in D^b (not only odd ones), every attained nonzero squared label has at most 6b difference words for b>=2. Support >=3: all words in a fiber are in a single six-unit orbit. Support 2: the nonzero cross product identifies the pair of active indices, and its norm and the sum of local norms determine the unordered local squared norms, since their sum and product determine the two roots. For either assignment of the norms to the two slots, the first digit has at most six choices and the nonzero cross product then fixes the second. Thus there are at most 12 choices. Support 1: the energy fixes a local norm, with at most six choices at each of b indices. Different support sizes cannot share a fingerprint except for the empty support and support one having zero cross products, which are separated by their energy. Zero itself has a single word, by injectivity.

In H, the number of representations r(d) of a difference d is 7 at zero, 4 for each of the six units, 2 for each norm-3 difference, and 1 for each norm-4 difference. Hence the additive energy is
    E=7^2+6*(4^2+2^2+1)=175.
For arbitrary disjoint masks A,B in the embedded H^b with sizes a,c, let m_d be the number of actual mixed edges with word d. Then sum m_d=ac and sum m_d^2 <=175^b by the product ambient energy. For each actual norm label, Cauchy bounds its squared edge multiplicity by 6b times the sum of m_d^2 on the label. A second Cauchy over the attained labels yields
    K >= (ac)^2/(6b*175^b).
For balanced masks n=delta*7^b, this gives
    K/n >= delta^3*(49/25)^b/(6b).
Thus even exponentially vanishing densities delta>=exp(-alpha*b), with alpha<log(49/25)/3, are excluded in the exact generic phase regime. This includes arbitrary coupled submasks rather than only full parity colors. No uniform control for exceptional phases, varying alphabet, or for the required epsilon/H certificate follows.

The independent doubled-Cartesian-coordinate replay verifies the local energy, all odd-difference deletion checks, all local opposite-parity unit-neighbor counts, and the full support-two fingerprint cap. It reconstructs the chosen prime representations from u^2+3v^2=4p, using a different enumeration, and evaluates every mixed edge using the integer squared norm (u^2+3v^2)/4. It reproduces all 12 configurations, gcds, radii, both minimum pin counts, active-prime counts, and palette cardinalities. It also computes compact rhombus controls at each n. These controls have not been optimized over translations, masks, or aspect ratios and are not matched in radius. Both programs use JavaScript BigInt; the second is an independent coordinate and enumeration algorithm, not a separate-language or external review.
