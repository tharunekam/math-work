# Strong-side template and quantitative losses for a single active outer pair

Assume the setup of C6-one-active-quadrants.md with both the local outer
pair and the opposite core pair nonempty. Label the four X_0 quadrants by
their strong choice in A_0,B_0 and their strong choice in X_1,X_2.
On discarding just the weak incidences, the remaining physical graph has
a 12-class quotient (extra quotient edges may be added within the two
designated pairs). All 20 permitted edges of this 12-class template
map to each of the Wagner graph F_3, the original Vega13, and the
two-column circulant on 12 sites. The companion JSON gives all 60
checked edge images via its three vertex maps and literal edge list.
For the actual physical graph, the omitted total weighted degree of
each central vertex is at most J. In particular this template alone
does not establish the sparse-half bound for arbitrary intermediate J.

There are stronger restrictions than assigning the two main pairs
arbitrary unrelated edge densities. Put T=t_0, J=t_1+t_2, h=1/3−s,
D=1/3−2T and x_i=t_i+h. Each of the two physical vertical densities
incident with X_0 is at most T/x_0. Averaging deg_local(a)≥x_0 on
the A_0 part, where local includes B_0 and X_0, gives total missing
A_0–B_0 mass at most T(T−h).

For an X_1–X_2 edge with endpoint u in X_1, write p for u's degree in
X_2. Then x_2−D≤p≤x_2 and u needs at least 1/3−2t_1−p mass in X_0.
Every one of its X_2 neighbors misses this whole set. The product
p(1/3−2t_1−p) has the same value x_2(T−t_1) at both ends of the
allowable interval, so concavity makes this a lower bound throughout.
Consequently the mean X_0 degree over X_2 is at most
x_0−(T−t_1)=x_1. Interchanging 1,2 shows the mean X_0 degree over
X_1 is at most x_2. Averaging the minimum-degree requirements on both
outer core classes now shows that the total missing X_1–X_2 mass is
at most D min(x_1,x_2).

Finally X_0 has at least x_0/3 incident edge mass in total. The two
outer verticals have at most T² each and the two other core incidences
have at most x_1 x_2 each. Necessarily 2T²+2x_1x_2−x_0/3≥0. Writing
d=1/6−T, this is 2(2d²−dJ+t_1t_2)≥0. These conditions apply to the
physical weights without replacing the full graph by the template.
