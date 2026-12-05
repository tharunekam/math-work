# Erdős 161(i)

The target asks for the relation on pairs of densities in [0, 1/2) giving the same asymptotic order for the least balanced-set threshold. The upstream declaration is pinned at [9097e2f](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/161.lean). Its definition requires both colours to occur even at density zero.

| Uniformity | Classification or remaining question |
| --- | --- |
| 1 | All densities give order n. For any witness at the least threshold T, each monochromatic vertex class has fewer than T vertices. Thus n+2 ≤ 2T, while n+1 is always an admissible threshold. |
| 2 | All densities give order log n. A random colouring bounds the threshold from above, while a monochromatic clique of order log n gives the lower bound even at density zero. |
| 3 | Positive densities give order √log n. Whether zero belongs to that class requires deciding whether the diagonal two-colour triple Ramsey numbers satisfy log R₃(k) = O(k²). |
| ≥ 4 | Positive densities give order (log n)^(1/(t−1)). The double-exponential lower bound for the diagonal Ramsey numbers at uniformity four and stepping up separate the zero-density class. |

For k ≥ t, the zero-density threshold at n is at most k precisely when some colouring of the t-sets of [n] has no monochromatic k-set. This is equivalent to n < R_t(k). In particular, an upper bound R₃(k) ≤ exp(Ck²) forces a monochromatic set of order √log n in every colouring. Conversely, a uniform lower bound of this order for the zero-density threshold at n = R₃(k) − 1 bounds log R₃(k) by O(k²). Failure of this upper bound means that the ratios log R₃(k)/k² are unbounded. It does not require these ratios to tend to infinity.

The positive-density theorem is due to [Dhruv Mubayi, Corollary 3](https://arxiv.org/abs/2611.33108). The [existing proof of part (ii)](https://github.com/lefttosolve2/open-math-agents/blob/802b8a9d29a44bcc9e05ec49acf4a8005fa24a87/proofs/Erdos161.erdos_161.parts.ii.lean) contains the upper and lower bound arguments. Its Git blob is 8bf06b32b48724f393d5fd08409f2b779b353ebb. Part (i) additionally asks for the zero endpoint and the cases t=1,2.

TOne.lean develops the uniformity-one case. The complete catalog answer remains open. In particular, replacing the unknown t=3 membership by the threshold equivalence from the question would leave the requested classification undecided.

## Formal milestones

The singleton module proves the uniform bound and its Θ conclusion. The graph module combines a two-colour Erdős–Szekeres recurrence with the positive-density random-colouring bound already present in the pinned part (ii) proof. Endpoint and RamseyCrossing connect the official balanced-colouring threshold directly to the pinned library definition of the diagonal hypergraph Ramsey number. InverseGrowth transfers a quadratic exponential bound through this finite inverse, and UniformityLift transfers zero-density upper bounds from uniformity four to all larger uniformities. The research checker prints the axioms of the exported conclusions.

## Approaches to the missing triples case

A pair-parity construction colours a triple by the parity of its three graph-edge colours. A graph clique whose edges all have colour b induces triples all of colour b. The two-colour graph Ramsey bound therefore forces monochromatic subsets of order log n, too large for a counterexample to the square-root logarithmic lower bound.

An ordered lexicographic product with red for a repeated lower fibre and blue for a repeated higher fibre also falls short. A monochromatic set can use two or more vertices in at most one fibre. For each colour, its maximum size in the product is exactly the sum of the two factor maxima minus one: use a largest base clique and place the largest inner clique at the appropriate extreme. Iterating a fixed nontrivial base therefore gives a largest monochromatic set of logarithmic order.

The outstanding condition concerns unbounded growth with k. Checking any fixed finite list of Ramsey numbers cannot decide it. [Mubayi, discussion following Corollary 3](https://arxiv.org/html/2611.33108v1)
