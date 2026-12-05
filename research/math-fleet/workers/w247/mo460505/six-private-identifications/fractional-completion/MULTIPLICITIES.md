# Three consecutive nonnegative integer indices

There are integral block multisets of indices 4,999, 5,000 and 5,001, each preserving the eight prescribed physical sections and three complete center pencils. Run `node verify-consecutive.cjs`. The three vectors are encoded by the center vector and two lists of changed entries. For each of the three the verifier checks nonnegative integer multiplicities and all 2,145 pair equations separately. All 94,709 allowed additional blocks already have compatible rooted physical fillings in the accompanying local verifier.

This gives a nonnegative integer multiset for **every index at least 12,492,501**, with the same fixed geometry at the specified multiplicity. Sums of t members of {4999,5000,5001} attain every integer from 4999t through 5001t. For t≥2499 these intervals meet or are consecutive, since 5001t+1≥4999(t+1). Their first lower endpoint is 4999·2499=12,492,501. Index one with nonnegative multiplicities remains to be constructed.
