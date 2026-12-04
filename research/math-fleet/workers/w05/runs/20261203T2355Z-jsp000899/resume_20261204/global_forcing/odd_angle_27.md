# Twenty-seven sites by a packing inequality for six-cliques

The [28-site redrawing theorem](odd_angle_28.md) and its structural rational-angle and half-distance consequences hold from 27 sites onwards. The 28-site argument's local types and maximal-clique inequalities are independent of its particular cardinality. There is one further constraint.

Suppose that on N=27 labels no monochromatic seven-clique exists. Two monochromatic six-cliques cannot have opposite colors. If they did, they would share at most one vertex. Delete the shared vertex from both, if present, leaving disjoint lists of equal size h∈{5,6}. Every cross edge is in the first or the second clique's color. Each member outside a maximal six-clique sees at most two of its members in the clique's color. Hence h²≤2h+2h, impossible. Distinct monochromatic six-cliques of the same color also cannot share an edge, as its own-color common-neighbor components would include two of size four, contradicting [the four-anchor bound](odd_angle_42.md).

Thus all edges in six-cliques have one color, and at each vertex their number is a multiple of five, since six-cliques through this vertex have disjoint sets of five other members. If d denotes the larger of its two color degrees, this number is at most 5 floor(d/5). Summing over all vertices yields

    sum_e m_6(e) ≤ (5/2) sum_v floor(d_v/5).

The notation and all other inequalities are as in [the previous certificate](odd_angle_28.md). In the [27-site rational certificate](verify_odd_angle_27.py), the weights on the outside-site count and endpoint-degree inequalities for the four-, five-, and six-cliques are respectively (0,3/7), (5/7,2/7), and (1,0). The six-singleton inequality has weight 9/14, and the new packing inequality has weight 3/10. Every weight is nonnegative. With the printed rational degree multipliers Y_h and Y_*=4545/14, the exact check on 3,391 local edge types and fourteen vertex types gives

    sum_e k_e + (3/2) sum_v j_v d_v ≤ 27Y_* = 122715/14 < 8775.

The exact monochromatic and mixed-triple identity requires 3 binom(27,3)=8775. Hence the seven-clique exists. From the directory containing both certificate scripts run

    python -B verify_odd_angle_27.py

Configurations lacking rational angles or the other stated field hypotheses remain outside these conditional results. For general-position rational-angle sets, these arguments combined with the real finite theorem retain the interval from eighteen through twenty-six.
