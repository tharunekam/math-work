# Predecessor ranks bound all later shortest lengths

Let S be a set of denominations with unique shortest multiset representations, and let f(n) denote the number of coins in a shortest representation. Suppose every power of two through 2^k belongs to S. For any denomination y greater than 2^k, if f(y−1)≤k, then

**f(n)≤f(y−1) for every n≥y.**

The first checked theorem proves this directly, without assuming anything about subsequent gaps. The second proves that predecessor ranks are nonincreasing along those high denominations when each satisfies the rank hypothesis. The third uses the previously checked global bound to supply the hypothesis for every high denomination once an extra coin is present strictly between 2^k and 2^(k+1), for a positive unbounded system with UniqueSSR. The Lean file also checks the first result against an explicit signature with B=2^k and m=f(y−1).

## Proof and scope

Take the first t≥0 with f(y+t)>m, where m=f(y−1). When t<2^m, the explicit representation by y and binary digits can exceed m only if all m low binary powers occur, so t=2^m−1. The same total has a second representation using 2^m and the optimum for y−1. Both have m+1 terms, but only the first contains y, contradicting uniqueness. When t≥2^m, appending each of 1,2,…,2^m at its corresponding earlier index forces all m+1 distinct powers into the unique optimum. They exhaust its cardinality while their sum is too small.

This is an auxiliary theorem for MO 489584. It leaves open whether the bounded-length alternative can coexist with unbounded gaps. The paper extension for general dyadic steps and the order-two obstruction have separate evidence. The kernel receipt here covers only the three declarations in the predecessor namespace.

## Verification

The final standalone source includes the previously checked ConditionalClassification.lean verbatim, including the registered IsRep and UniqueSSR definitions. The pinned read-only Lean 4.33.1 run exited successfully and reported only propext, Classical.choice and Quot.sound for each new theorem. The exact source, runtime pins, guard description, hashes and per-declaration axiom sets are recorded in verification.json. The full compiler output is in kernel.log. The official root checker and upstream submission process were not invoked.

In the original runtime layout, replay with `bash coin/resume-formal/check.sh`. The script uses the common shared runtime lock and immutable prebuilt imports. Run `sha256sum -c SHA256SUMS` from this directory to check the listed artifacts.

The December 3 desk discussion by @umbrelllllllllllllla supplied an antecedent grid estimate for two denominations. The proof here extends the binary-grid argument to an arbitrary shortest multiset for y−1 and independently derives the stated unit-step ceiling. The earlier November 30 desk note by @i-kacba records overlapping bounded-length mathematics for the first nonbinary denomination. See the public desk source excerpts recorded separately in the worker audit.
