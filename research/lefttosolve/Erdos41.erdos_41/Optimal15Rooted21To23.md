# Exact fixed-prefix cubic prices at ranks 21 to 23

These finite prices prescribe the first fifteen entries to be the unique optimal normalized fifteen-point row. Both a dynamic strict branch-and-bound on triple-sum masks and a fixed-price pair-difference enumeration gave the same bounds.

| Total rank | Exact price | Appended entries attaining it |
| --- | --- | --- |
| 21 | 477/400 | 4068, 4977, 6925, 7672, 9540, 10873 |
| 22 | 13163/10648 | 4368, 5277, 6926, 7673, 9563, 11013, 13163 |
| 23 | 8898/6859 | 3969, 5302, 6380, 8898, 10214, 11735, 13384, 15155 |

For the lower bounds, the standalone verifier starts at the prescribed row and requires each new entry x to satisfy the strict deadline. Let P be the old pair sums, and D the set of nonnegative old element differences. Since x exceeds the largest old entry, a collision involving one new x and an old triple exists exactly when x−a is in P−P for some old a. A collision involving two new copies exists exactly when 2x belongs to P+D. Two new triple types that could share a sum would also give one of these old-to-new tests by padding with an old element. Distinct triples with the same count of x are separated by the old pair or singleton uniqueness. No triple using three x equals an old triple.

The source first tests the proposed row by storing all unordered triple sums explicitly, then verifies every one-based cubic deadline and equality at a tight rank. It computes each strict tree using bitsets for the positive P−P values and explicit checks of 2x against P+D. The successive nonempty layer sizes appear in the receipt. For rank 23 the final two layers have 38 and zero rows. All three strict trees terminate empty. Run `node verify_optimal15_pair_frontiers.mjs` to reproduce the receipt.

The branch-and-bound search used a separate triple-mask implementation. Its outputs took 4,212, 17,751 and 84,433 recursive visits respectively. Neither these computations nor the fixed initial conditions assert a lower bound for the unrestricted optimizers at ranks 21 to 23.
