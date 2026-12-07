# Whole factor-list bounds

The new `factor_list_square_bound` proves a simultaneous replacement for every factor in an arbitrarily long list. Its two sides compare the original code plus one and product against the code with every repeated exponent replaced by two and the corresponding squared-prime product. The theorem includes an arbitrary initial code.

The proof accumulates the exact excess product of p^(a−2). Each original block and its place value are at most this factor times the replaced block and place value. Induction gives the whole-code inequality, and the same excess product splits the represented integer exactly.

The new `factor_tail_bound` proves that any suffix with valid digit blocks and each block place value bounded by its represented factor cannot increase the code-plus-one ratio. `large_repeated_block_width` verifies this condition for every base at least 37 and exponent at least two using the usual decimal-width estimates.

All three declarations passed native Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 with empty compiler output. Their axiom closures contain only propext and Quot.sound. These generic lemmas still require a bridge from the registered prime-factorization definition to their explicit block representation.

An independent review tightened the square terminal-exponent bound from 43 to 41. Its updated source also passed the pinned kernel. The remaining finite support for the ordinary perfect-power argument is therefore the twelve primes at most 37.

The new specialized independent arithmetic replay checks this support under the previously established unconditional exponent caps. The square branch forces the prime two and even exponents, visits 691504 nodes and 86954 surviving leaves, and finds zero fixed points. The cube-full branch permits every exponent at least three, visits 7864 nodes and 70 surviving leaves, and also finds zero fixed points. These two computational receipts are ordinary exact Python checks. Their conversion into a kernel-checked finite certificate is ongoing.
