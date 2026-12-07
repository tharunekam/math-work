# A physical line either forces a seven-direction overlap or lies in at most 35 Pasches

Suppose the hypothesis of the [six-direction neighborhood theorem](pasch-neighborhood-caps.md) holds at every center. For every physical line e, its number d of Pasches satisfies
$$
 d\le 65-13\sqrt5<36.
$$
This holds for all mixtures of the two STS(13) plane types.

Use the [three physical classes](three-cap-degree.md) on e={a,b,c}. Each Pasch through e supplies three distinct exterior points, one in each of T_a,T_b,T_c. The exterior triples from separate Pasches are disjoint, and each T_z is a physical cap. At root a every Pasch supplies one neighboring a-ray pairing its T_b and T_c points. Its T_a point lies on a different ray. The thirteen physical planes containing e give thirteen groups, with k_i Pasches, k_i neighbor directions and k_i points of T_a in group i. We have d=Σk_i and 0≤k_i≤3.

Let Q range over the 130 planes containing a and missing the other two points of e. Put x_Q equal to the number of neighbor directions in Q and y_Q equal to the number of T_a points in Q. The [opposite-cap parity bound](pasch-neighborhood-caps.md) gives x_Q≤4. The maximum cap size six in either STS(13) gives y_Q≤6. Each of the d neighbor rays lies in twelve such Q, as does each of the d points of T_a. Therefore
$$
\sum_Q x_Q=\sum_Q y_Q=12d.
$$
For the product count choose a neighbor ray and a T_a point. Their directions at a are distinct. Together they determine exactly one rooted plane. It contains e precisely when they come from the same group. Consequently
$$
\sum_Q x_Qy_Q=d^2-\sum_{i=1}^{13}k_i^2.
$$
Multiplying the two nonnegative defects on each plane and summing gives the exact identity
$$
 0\;\le\;\sum_Q(4-x_Q)(6-y_Q)
 =3120-120d+d^2-\sum_{i=1}^{13}k_i^2 .
$$
Cauchy's inequality gives Σk_i²≥d²/13. It follows that (65−d)²≥845=13²·5. With d≤39 the positive square root yields the stated bound.

For d=35, the least possible integer sum of squares is 97, obtained with nine 3s and four 2s. Thus the integral product sum is at most 48. On at least 82 of the 130 planes either x_Q=4 or y_Q=6. In the all-cyclic case there are eleven 3s and two 1s, so the product sum is exactly 44 and at least 86 planes attain a bound. The two equalities are disjoint: four neighbor rays contain only T_b and T_c points, leaving at most four positions for T_a in Q. The [arithmetic replay](three-cap-product.cjs) enumerates each possible local degree profile and gives its exact [product sum](three-cap-product.json).
