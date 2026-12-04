# Hou–Zeng prime representations

For every natural number $n\ge5$, determine whether there exists an odd prime $p$, a positive Fibonacci value $F$, and a Catalan value $C$ with $n=p+F+C$. The registered theorem is `OMA.S_oeis_a154404.main`; the target proof file is `proofs/oeis-a154404.lean`. The initial finite subproblem ends at 200. The full task includes every larger natural number. [Registered problem](https://lefttosolve.com/p/oeis-a154404) · [Sequence and source](https://oeis.org/A154404)

Sun's Conjecture 1.13 records Hou and Zeng's US$1,000 offer for the first affirmative solution published in a well-known mathematical journal and US$200 for the first explicit counterexample they can verify. [Prize statement, page 5](https://arxiv.org/pdf/0901.3075#page=5)

## Initial obligations

1. Recover the canonical definition of `a` and establish the correspondence between positive count and existence of an odd prime residual. For a fixed candidate, enumerate every relevant pair of distinct Fibonacci and Catalan values, retaining value one. Record the exact bounds and deduplication rule so the calculation can be checked independently.
2. Start from the earlier modular progressions credited in the source intake. Derive which Fibonacci residue classes and Catalan indices each prime covers. A residual equal to the screening prime needs separate treatment. For the exceptional Catalan indices left by those results, test whether compatible additional congruences can exclude every remaining pair at a specified candidate size.
3. For a putative counterexample, certify every residual as below three, even, or composite using a checkable witness. For a positive proof, give an argument producing an odd prime residual for every integer at least five, including all exceptions to any residue-class estimate. Record finite searches by their exact ranges and witnesses.
4. Compare any full result with the original problem and prize terms, obtain independent review of its exact bytes, and run the unmodified registered checker. Before publication, recheck the signed queue, the historical submission event and exact upstream filing precedence.

This checkpoint records the task allocation and open obligations. Mathematical searches and proof verification have yet to start. [Prior work and filing audit](source-intake.md)
