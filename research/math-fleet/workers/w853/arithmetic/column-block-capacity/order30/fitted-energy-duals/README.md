# Strict order-30 comparisons for fixed first and second distances

A prefix lists distances in increasing order of their assigned value. Giving values 1 and 2 to specified distances fixes a cylinder of 27! permutations. Each pair file records integer witnesses for disjoint prefixes inside that cylinder.

Run `node verify.cjs` in this directory. The verifier starts at each pair and follows all unused next distances. Increasing assignment on the unfilled distances minimizes the remaining squared displacement by rearrangement. A minimum at least 164 invokes the stock reflection-energy comparison. Every other terminal prefix has a positive directed lower bound from the stock four-block tangent with a nonnegative quadratic energy multiplier. The verifier recomputes every free-edge inequality using integers, checks each terminal contribution, and reconstructs the full 27! count. Its fixed inputs use the conservative stock threshold 164 independently of the sharper order-30 result at 162.

The price fitting code and fixed comparison inputs come from the worker’s existing fitted-price construction, tree b046a2c93a556b92dec339ad4977876c86024851. These are finite strict cases of OEIS A085807. The full statement at order 30 still has other cylinders.
