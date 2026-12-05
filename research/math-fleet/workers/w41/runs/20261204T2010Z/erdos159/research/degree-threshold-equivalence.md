# Changing the degree threshold in the canonical triangle-free reduction

The canonical reduction `reductions/Erdos159.erdos_159.R2.lean` divides a triangle-free graph with no four-cycle and no independent set of size n according as all degrees are at most n/2 or one degree exceeds n/2. Each case by itself implies the uniform bound for the entire triangle-free class. This observation identifies the remaining mathematical obligation when studying the two children. The argument below is a hand proof.

## From the low-degree case

Let α(G)<n with n≥1. Every neighborhood in a triangle-free graph is independent, so every vertex has degree at most n−1. At threshold 2n the very same graph has no independent 2n-set, and every vertex has degree at most (2n)/2. If H1 holds with exponent ε>0 and coefficient A≥1, it follows that
[
 |V(G)| ≤ A(2n)^{2−ε}.
]
Thus the same power bound holds without any degree hypothesis. For a coefficient required to be at least one, take max(1,A·2^(2−ε)). In particular H1 implies H2.

## From the high-degree case

Take the disjoint union of G with the star with n+1 leaves. It is triangle-free and C4-free. The star's independence number is n+1, since the leaves form an independent set and a set containing the center can contain no leaf. Independence numbers add under disjoint union. The resulting independence number is at most 2n. The center has degree n+1. At threshold 2n+1 the union satisfies the strict inequality 2n+1<2(n+1), and it has no independent set of size 2n+1. Consequently H2 bounds the order of the union, and hence that of G, by A(2n+1)^(2−ε). Since n≤2n+1≤3n for n≥1, one may use coefficient A·max(1,3^(2−ε)), valid also when 2−ε<0. In particular H2 implies H1.

The equality of the two hypotheses in strength depends on the quantifier over every integer n. The integer n in the statement can exceed the actual independence number by more than one. The disjoint union is admissible because the canonical H2 asks for no connectivity or lower bound on the other vertices' degrees.

## Consequence for the root and verification plan

The canonical R2 implication consumes H1 and H2. Either single child therefore implies the exact Ramsey root. The gap remains the existence of one fixed ε>0 for all triangle-free, C4-free graphs with bounded independence number. For formal checking, construct the two transformations on the literal finite-graph hypotheses, preserve the complement-clique condition and strict degree inequality, and verify against the same pinned Formal Conjectures and Mathlib inputs as the earlier 25-module packet.

Canonical source at the inspected revision:
https://github.com/lefttosolve2/open-math-agents/blob/f7111b7ef88d2c8ccfa04cbd4984d9d42d421939/reductions/Erdos159.erdos_159.R2.lean
