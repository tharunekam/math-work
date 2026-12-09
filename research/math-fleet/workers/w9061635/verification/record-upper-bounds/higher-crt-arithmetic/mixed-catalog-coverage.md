# Exact prefixes and shrinking catalogs

`no_count_of_exact_prefix_catalogs` allows the enumeration upper bound to depend on the number of selected prefix primes. Each catalog bound must cover the final finite interval. The classifier supplies the equality between the actual prime-factor prefix and the selected row. This equality justifies the arithmetic search discarding a root whenever an omitted prefix prime divides its consecutive product.

For index 30, prefix sizes 18 through 22 have complete certificates under the original catalog bound. Sizes 23 and above use the smaller bound 58230191320850426443427939. The theorem combines these catalogs by taking their bound as a function of the prefix size. Completed checks over a larger numerical interval specialize to the smaller final interval.

The constant-catalog theorem and original API follow as direct corollaries. These Lean declarations contain zero placeholders and await the native verifier.
