# A residue cover with 763,021 consecutive covered integers

For all 10,070 primes through 105,533 the explicit residue vector covers precisely the interior of [0,763022] and leaves both endpoints free. Direct enumeration checks 763,021 intervening integers and 2,068,668 row incidences. By the Chinese remainder theorem this gives an actual gap of length 763,022 between consecutive reduced residues, and the covering definition implies Y(105533)≥763021. The previous independently kernel-accepted finite interval had width 760,695. The new vector has been checked in integer arithmetic. Its Lean kernel replay is still pending.

Starting from the earlier 760,696-gap vector, the search extends the ordinary interval to [0,763000]. Each update chooses a currently bare site, tries a sampled list of prime rows, and changes a row's residue to cover that site. The score uses the number of newly covered sites and the number of positions that would lose their last covering class. Three deterministic searches reduce the uncovered count from 142 to 51, then 8, then zero. Extending to the adjacent uncovered integers and translating the residues produces the recorded endpoints. The final checker independently generates the primes by Eratosthenes' sieve and tallies each integer.

```sh
node repair-window.cjs ../protected-menu/gap-760696.json > reproduced.json
cmp reproduced.json gap-763022.json
node verify-vector.cjs gap-763022.json
```

The vector has SHA-256 `6aa190e5672e364393f3c4e089b9d8d9761b1d66fe2df14673d7e857091f564c`. The full asymptotic question remains open.
