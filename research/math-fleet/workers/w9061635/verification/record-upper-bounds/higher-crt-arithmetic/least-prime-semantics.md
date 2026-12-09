# Lean semantics for the least-prime tree

`least_additional_prime_le_of_completion` proves the exact cutoff used to close a branch. If the next prime were beyond the cutoff, the observed prefix would be constant up to that cutoff. The completion theorem would then force the selected product times the next required primes to fit below the cap, contradicting the recorded strict tail bound.

`no_count_of_least_prime_children` combines all finitely many next-prime cases. Each child is supplied with the enlarged exact observed prefix. `pronic_prefix_two` supplies the root case for every positive consecutive product. The existing exact-prefix CRT checker supplies the leaf interface, including the absence of skipped primes.

These declarations contain zero placeholders. Native elaboration and the finite numeric kernel certificates remain pending.
