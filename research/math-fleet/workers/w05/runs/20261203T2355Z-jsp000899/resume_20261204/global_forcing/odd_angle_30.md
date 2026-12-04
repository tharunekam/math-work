# Thirty sites force a monochromatic seven-clique

Every general-position [doubled-angle redrawing](odd_angle_doubling.md) on at least thirty sites contains a monochromatic seven-clique. Consequently the original sites lie on a circle with possibly its center. By [rational-angle descent](rational_angle_924.md) and the [circle projectivity bound](rational_angle_circles.md), the same structural conclusion holds for all general-position rational-angle configurations in this range. The global half bound also holds in this range for all totally positive unit squared palettes by the [unit criterion](cm_unit_directions.md).

It suffices to consider thirty labeled sites and suppose they contain no monochromatic seven-clique. For each edge e let k_e count the triangles of one sign containing e and let m_e count maximal monochromatic five-cliques containing e. Maximality here uses the sign of e and inclusion among monochromatic cliques on the thirty labels. Every such five-clique contributes three distinct common neighbors in a separate component of the same-color common-neighbor graph, because [each such graph is a disjoint union of cliques](odd_angle_54.md). Thus for k_e<6 we have m_e≤1. For k_e>6 we have m_e≥1: a component of size four gives k_e≤6 by [the four-anchor line bound](odd_angle_42.md); if no component has size three or four, there are at most three components of size at most two, or at most six singleton components. Hence in both ranges, including equality,

    k_e−6 ≤ m_e(k_e−6).

Consider any maximal monochromatic five-clique H. An outside vertex can be joined in the same color to at most two of its members. Indeed if it sees three in that color, the forbidden induced complete graph missing one edge on five vertices forces its edge to each remaining member to have that color too. This would extend H. Each exterior vertex therefore contributes at most once to the sum of the monochromatic triangle counts over the ten edges of H. The internal contribution is exactly ten times three. Hence

    sum_{e inside H} (k_e−6) ≤ 30+(30−5)−60 = −5.

Summing over H shows sum_e m_e(k_e−6)≤0 and hence sum_e k_e≤6 binom(30,2). Each monochromatic triple is counted on three edges, while the elementary [mixed-triple count](odd_angle_54.md) gives mean edge count at least (30−5)/4=6.25. This contradiction proves the result. The stated implications use only the existence of the seven-clique on any chosen thirty labels; its circle then excludes noncentral outsiders throughout the original full configuration.
