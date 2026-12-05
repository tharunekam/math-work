# Optimal adaptive residue certificate for the 190-point interval

The canonical Lean theorem `Wheel73Cover.canonical_exact_value` gives `Erdos687.Y 73 = 189`. The weighted upper proof has 125 terminal certificates. The following distinct claim concerns the size of proofs in the specific decision-tree model used for this upper bound. Its lower bound has a replayable exact integer certificate.

## Statement and model

After fixing parity, identify the 95 surviving positions with the integers from 1 through 95. Each of the twenty odd primes from 3 through 73 can remove one residue class. At each internal node, query any unused prime and create one child for each of its residues. The next queried prime may depend on previous answers. A terminal node requires nonnegative point weights on the holes for which the total mass strictly exceeds the sum, over unqueried primes, of the largest mass of any one of their residue classes.

The minimum leaf count of such a tree is **125**, including minimization over the first queried prime. An attaining tree queries 3, 5, 7 and, at two exceptional triples, 11. The upper certificate resides in `../../weighted-73.json`.

## Lower certificate

For a fixed assignment of classes let a fractional cover assign nonnegative rational masses to residue classes of each free prime, with total at most one for each prime. Every hole must receive at least one unit when the masses of all containing classes are added. For arbitrary nonnegative point weights, multiply each coverage inequality by its point weight and add. Each prime contributes at most its maximum class weight. Consequently, the total point weight is at most the sum of the maxima. A node with a fractional cover must therefore branch.

The verifier reads 307 fractional covers from the JSON shards. Every class is checked to lie in range, every coefficient is checked positive, and all 19,171 coverage inequalities and all prime budgets are checked after clearing denominators. Three further implications preserve feasibility.

- Reflection (i\mapsto96-i) preserves the interval and sends a class (r) modulo (p) to (96-r) modulo (p).
- Forgetting a fixed assignment frees a prime, which can concentrate its entire budget on its formerly fixed class.
- If the unassigned primes have reciprocal sum at least one, mass (1/p) on every class of (p) gives a fractional cover.

Every tree has a leaf. If a node is fractionally covered, its leaf count is at least the smallest free prime. More generally, to certify a lower bound (t>1) at a fractionally covered node, every possible query (p<t) must have child bounds whose sum is at least (t). Queries (p\ge t) already have at least (t) children. When the certificate supplies no fractional cover, the verifier uses the unconditional bound one.

Six two-prime nodes use a strengthened lower bound. At ((3,1),(5,2)) and its reflected assignment the bound is 17. At ((3,1),(7,2)) and its reflection the bound is 15. At ((5,2),(7,2)) and its reflection the bound is 13. Each bound is proved against every available choice of the third query. At each one-prime node a separate integer bound is proved against every available choice of second query. For each of the twenty first primes, the resulting child bounds sum to 125. These steps check 376 nontrivial query inequalities.

## Reproduction and scope

Run `python3 verify_optimum.py` from this directory. The verifier uses only the standard library, arbitrary-precision integers, and exact rational reciprocal sums. The search that selected the witnesses and local thresholds is unnecessary for replay. The same script independently checks the attaining strict weighted tree, including its full coverage of residues and all 125 strict inequalities.

The optimization certificate has an exact standalone Python verifier. The universal path-product bound in `../DecisionLeafCount.lean` was separately proved in Lean. The finite canonical equality has its own full Lean proof and hosted receipt. The result counts terminal occurrences in a tree of complete-prime queries. A circuit sharing symmetric subproblems, binary tests grouping residues, or a different terminal criterion defines a different complexity measure. The asymptotic growth conjecture in Erdős 687(i) remains open.
