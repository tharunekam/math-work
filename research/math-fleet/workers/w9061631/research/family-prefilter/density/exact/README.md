# Exact global coverage of all 2,677 fixed families

Among indices `k` for which `p=278460k+1` passes the registered 25 masks, the finite Type-I bank covers **99.998062807392064900…%**. Among the corresponding invertible residue classes it covers **99.998100865185936243…%**. The residual frequencies are **19.371926079350996…** and **18.991348140637565…** per million. The full rational numerators and denominators are in [exact-results.json](exact-results.json).

The common period of the index has 909 decimal digits. Every class `k mod T` specifies one distinct class `p = 278460k+1 mod 278460T`. Invertibility here means `gcd(278460k+1,278460T)=1`. By the prime number theorem for a fixed arithmetic progression, all invertible classes have the same asymptotic frequency among primes. The second percentage therefore also equals the limiting coverage among primes in this registered wheel and mask stage. Among *all* primes, the limiting fraction that simultaneously has the required wheel residue, passes the 25 masks, and misses the finite bank is **0.00000000000000022915646575499112…**. Further divisor restrictions in the registered parent are outside this count. [Prime number theorem in arithmetic progressions, MIT 18.785, problem 5](https://math.mit.edu/classes/18.785/2021fa/ProblemSet9.pdf#page=7)

## Exact factorization

A family `(a,d,f)` covers the indices in the single class obtained by solving `5ad | 278460k+1+f`. Factor the reduced modulus and fix the coordinates at 2, 3, and 5. Their full period is 360,000. The 20 conditions involving only these primes leave 75,078 small starting residues.

Outside these coordinates a family has zero, one, or two prime factors. A unary condition specifies residues at just one outside prime. For each outside prime power the verifier counts all surviving local residues after its unary conditions and registered mask. For the prime-compatible count it also requires the physical residue `278460k+1` to be nonzero modulo that prime. Higher-power coordinates are counted with all their lifts.

Exactly 38 outside primes participate in binary conditions. The small coordinates produce 360 distinct binary networks, including all their active unary restrictions. The other outside primes are independent and contribute an explicit local product. The complete source tests each ordinary and prime-compatible case separately. In every binary restriction the outside factors occur to exponent one. Residues at an outside prime that have identical incidence at every neighboring forbidden pair can therefore be aggregated, with their exact integer multiplicity.

For an active network, select a prime coordinate, condition on every possible residue, propagate the resulting forbidden values to its neighbors, and multiply the counts of connected components. Isolated coordinates contribute the sum of their allowed weights. The primary replay computes exactly 8,321,708 cached component states across the ordinary and invertible counts. Finally, sum each network count against the exact number of admissible independent coordinates with that small-prime profile.

The second program reconstructs every reduced class by modular inversion. It computes the independent-coordinate weights from the original divisibility condition on explicit two-modulus CRT representatives. In the interacting graph it chooses a set of vertices meeting every cycle. For each possible assignment there, the remainder is a forest. Child-to-parent messages sum over clean labels and weight every allowed edge explicitly. A subtree's message is reused only for boundary assignments inducing identical forbidden-value signatures. This algorithm counts both residue populations in a single traversal. It also independently reproduces all 360 outer multiplicities and both full denominators.

The all-index rational result lies strictly between the earlier certified Bonferroni endpoints in [the original interval](../interval.json), by cross multiplication of exact integers.

## Native Node replay

Run the following with the registered parent at its immutable Git blob `2150a04f5e8de94335121fa6b1e97b2f2e2515d3` and the 2,677-family JSON bank. Each half-open range contributes exactly 30 network profiles. The group files give the expected values.

```sh
node exact-density.mjs range families-1e19.json registered-R2.lean 0 30
node forest-verifier.mjs range families-1e19.json registered-R2.lean 0 30
node exact-density.mjs aggregate families-1e19.json registered-R2.lean groups-*.json
node forest-verifier.mjs aggregate families-1e19.json registered-R2.lean forest-*.json
```
