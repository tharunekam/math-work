# Read-once state complexity of Sidon sets

Let a deterministic program read the `n` padded base-`b` digits of an integer, with at most `W` states in each layer. The transition and even the order of reading the digit positions may depend on the length. If its accepted integers form a Sidon set `A`, then

$$|A|\le (bn+1)W.$$

At a cut, every prefix that reaches a state can be followed by every suffix accepted from that state. The two digit ranges contribute additively to the resulting integer, including when positions are read out of order. If two prefix contributions and two suffix contributions differ, the four crossed words give two equal sums. The Sidon property forces one pair of contributions to agree.

For each accepted word consider the first transition after which its state has more than one reaching prefix among accepted words. Its source has one prefix and its target has one accepting suffix. Thus that labeled edge identifies the entire word. A word with a unique prefix at every cut is identified by its final state. The labeled edges and final states together give the stated capacity.

A fixed finite automaton in any fixed integer base consequently recognizes at most `O(log N)` elements of a Sidon set through `N`. Leading-zero padding can be implemented with one extra state. The powers of a base `b ≥ 2` give the logarithmic order. Their pair sums determine their two exponents, including equal exponents. For `b=2` an equal-exponent sum has a single binary digit and a distinct-exponent sum has two.

Applying the bound with `N=b^n`, an Erdős 39 witness requires at least `N^(1/2−o(1))/(bn+1)` states in any such exact one-pass recognizer. In bits of memory this gives `(1/2−o(1)) log₂ N`. Existence of a dense infinite Sidon set remains open.

`SidonReadOnce.lean` formalizes the rectangle implication and the injection into the disjoint union of labeled edges and final states. The abstract program records value splitting, state-determined prefix/suffix splicing, and deterministic transitions. `SidonDigitProgram.lean` verifies these conditions for an actual layered digit machine with position-dependent transitions and digit weights. It proves the splicing lemma and the slot injection for the distinct accepted integer values. The finite-state counting and asymptotic consequences above are ordinary mathematical deductions.

The two accompanying receipts record the stock Lean 4.33.1 check with warnings treated as errors. The proof needs only core imports.

For context on automatic/sparse sets and polynomial-growth regular languages, see [Bell, Block Gorman and Schulz, *A dichotomy for k-automatic expansions of Presburger arithmetic*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8B56A89B78B1EF1DC6BDA34066186F5D/S0008414X2610234Xa.pdf).

The [communication bound](communication.md) uses both Sidon difference budgets to handle two-party protocols and multiple left-to-right passes. The exhaustive verifier checks 37,948 Sidon subsets across five interval grids.
