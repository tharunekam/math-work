# Twenty-six sites by counting the missing clique incidences

The [27-site doubled-angle theorem](odd_angle_27.md) and its structural rational-angle and global half-distance consequences hold for N≥26. Suppose a 26-label restriction has no monochromatic seven-clique. Retain the edge types, vertex types, maximal-clique inequalities and endpoint identity from the [28-label certificate](odd_angle_28.md), and the [six-clique packing inequality](odd_angle_27.md).

For each maximal monochromatic six-clique H, let a_0(H) count outside sites none of whose edges to H has the color of H. The own-color incidence count from H to its exterior is sum_{v in H} d(v)−30, where d(v) is the vertex's degree in H's color. Each exterior site contributes at most two incidences; the a_0(H) listed sites contribute none. Hence

    a_0(H) ≤ N+9−(1/2)sum_{v in H} d(v).

The edges with six singleton components assigned to H form a subset of the star joining its circle center to a second class of ring sites, as shown in [the 28-label proof](odd_angle_28.md). Both endpoints of every assigned edge belong to the a_0(H) sites. Thus at most a_0(H) edges are assigned, also when the center is absent. Summing over H gives

    sum_e [ 1_{c_e=(1,1,1,1,1,1)} − m_6(e)((N+9)/15−(r_e+s_e)/10) ] ≤ 0.

In the [exact certificate](verify_odd_angle_26.py), the weights on the two maximal-clique inequalities for sizes four, five and six are (0,3/8), (5/24,5/12), and (17/66,49/66). The packing inequality weight is 235/792 and the new incidence inequality weight is 47/48. The rational multipliers in the verifier satisfy the required inequalities on every one of 3,097 possible edge types and thirteen vertex types, giving

    sum_e k_e + (3/2) sum_v j_v d_v ≤ 26·237389/792 = 3086057/396 < 7800.

The exact three-site count on 26 vertices requires 3 binom(26,3)=7800, producing the contradiction. Replay both the local coefficient inequalities and the comparison from the directory with the 28-site component enumerator:

    python -B verify_odd_angle_26.py

Thus a seven-clique occurs on any 26-label restriction. The earlier geometric results imply that every general-position rational-angle configuration of size at least 26 belongs to a circle with possibly its center added. All normalized totally positive unit squared-length configurations in this range satisfy the global half-distance inequality as well. The interval from eighteen through twenty-five and the unrestricted real problem are not resolved by this argument.
