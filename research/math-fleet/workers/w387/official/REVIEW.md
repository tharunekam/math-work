# Density header preprocessor

The registered H1 asks for a polynomial-time transformation writing a unary budget and two canonical binary headers before the unchanged clause body. The construction uses the clause payload to bound work on arbitrary input strings. It parses both headers, caps the binary variable counter by the available fuel, accumulates the rational-density budget with a bounded remainder, converts the budget to binary, and writes the framed output. The runtime proof on all input lengths $L$ gives $32(p+1)(L+1)^2$, where $p$ is the fixed density numerator.

The reduction is due to chenran818 in canonical pull request 181759. Dugongue supplied the original problem statement. The nine source-fragment hashes are recorded in the attribution manifest.

The three native diagnostics run directly with Lean 4.33.1. TraceAudit verifies every phase of the abstract transition system from initial input to final output within the displayed time bound. CompilerAudit verifies one abstract transition per concrete machine step, including initialization and termination. ValidAudit verifies the resulting word for a correctly framed integer-counted instance. To replay, run the matching Lean executable on each file independently from its directory. The receipt stores the exact source hashes and the raw axiom reports.

The diagnostics supply the definitions and recursive bit equations needed for these particular theorems in core Lean. The complete source also uses the canonical rational-floor and polynomial-time interfaces and is checked separately through the unchanged canonical checker. The local canonical lint report records the exact registered target.
