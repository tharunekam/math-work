# Density header preprocessor

The registered H1 asks for a polynomial-time transformation writing a unary budget and two canonical binary headers before the unchanged clause body. The construction uses the clause payload to bound work on arbitrary input strings. It parses both headers, caps the binary variable counter by the available fuel, accumulates the rational-density budget with a bounded remainder, converts the budget to binary, and writes the framed output. The runtime proof on all input lengths $L$ gives $32(p+1)(L+1)^2$, where $p$ is the fixed density numerator.

The reduction is due to chenran818 in canonical pull request 181759. Dugongue supplied the original problem statement. The nine source-fragment hashes are recorded in the attribution manifest.

The three native diagnostics run directly with Lean 4.33.1. TraceAudit verifies every phase of the abstract transition system from initial input to final output within the displayed time bound. CompilerAudit verifies one abstract transition per concrete machine step, including initialization and termination. ValidAudit verifies the resulting word for a correctly framed integer-counted instance. To replay, run the matching Lean executable on each file independently from its directory. The receipt stores the exact source hashes and the raw axiom reports.

The diagnostics supply the definitions and recursive bit equations needed for these particular theorems in core Lean. The complete source also uses the canonical rational-floor and polynomial-time interfaces and is checked separately through the unchanged canonical checker. The local canonical lint report records the exact registered target.

## Integrated kernel and pinned arithmetic checks

Lean 4.33.1 kernel-checks the both-endpoint state simulation, all five computation phases, the explicit quadratic bound, and the emitted integer frame together in DensityHeader.integrated. The integrated source uses the same machine transition definitions and a source hash in its result. Its time witness is the explicit evaluation function 32(p+1)(L+1)^2. The integer-validity conclusion holds for every body long enough to fund n decrements.

Pinned hosted run 47530778288 compiled all seven arithmetic lemmas, including the rational floor identity, in the actual canonical Mathlib environment. The original standalone header diagnostic flagged one failed rewrite and three redundant tactic combinators. The adjacent archive contains the original source, both module compiler outputs, all seven successful axiom reports, and the partial module result. The revised complete source fixes the rewrite and these warnings, uses explicit finite alphabets, and supplies a native-verified witness for the type-valued output-time record.

## Remaining time-bound diagnostic

Run 47539358837 found that the Mathlib simplifier cancels a positive factor from an inequality before the bound is used in the failed-decrement case. The corrected proof first bounds the borrow steps by one transition budget and then uses multiplication monotonicity and transitivity explicitly. A fresh integrated native check passes with the three standard axioms. The round-four source also discharges each case of the two finite enumerations by decision. The canonical checker tests this source on the full Mathlib imports.
