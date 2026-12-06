# A necessary condition on the four lightest weights

Every signing of the nine-factor product that is flat through degree 23 must have a nongeometric row among weights 1 through 4. Here geometric means ε_k(t)=η_k^t for η_k∈{−1,1}. The five remaining rows can be arbitrary functions with values ±1 and constant +1.

Substitution X↦−X allows η₁=1. Given η₂,η₃,η₄, enumerate signs of rows 5 through 9 in order of their weighted degree, testing the actual product coefficient after assigning all divisors of that degree. Every unassigned term has higher degree, so rejecting a prefix with a coefficient outside {−1,0,1} loses no valid continuation. The eight maxima in mask order (+++), (−++), (+−+), (−−+), (++−), (−+−), (+−−), (−−−) are exactly 1, 3, 1, 10, 1, 22, 1, 21. The complete trees have 2, 4, 2, 14, 2, 65, 2 and 71 recursive visits.

One implementation multiplies all nine truncated series directly over BigInt at each node. The other uses nP_n=∑_{j=1}^n L_j P_{n−j}, with L=X P'/P the sum of the individual signed factors' logarithmic derivatives. For a free row A(Y)=∑a_jY^j, its logarithmic derivative has coefficients l_j=j a_j−∑_{i=1}^{j−1}a_i l_{j−i}. Composition Y=X^k contributes k l_j in degree kj. The runtime checks an explicit integer bound before using JavaScript numbers. Both implementations agree at every reported maximum and tree size. The receipt retains a witness for each attained degree.

This includes the dyadic pairing construction in which the first four rows are geometric and the pairs (1,2,4,8) and (3,6) reduce to arbitrary high sign series at weights 16 and 12. The full nine-factor question allows nongeometric light rows.
