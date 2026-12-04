# Independent review of the A401609 search

The completed table contains 125 probable-prime hits, one for every index from 876 through 1000. I compared all seven fields in every output row with the combined raw and recovery CSVs. The sorted rows agree exactly, including all nine recovery rows. Every GMP return value is 1. The candidates range from 9,674 to 11,264 bits. The exact sequence counts, primality certificates for these candidates and the universal conjecture remain open in this work.

## Eligibility and checks

The canonical statement uses the first `n` primes, counts distinct prime values and requires `d ∣ P(n)` and `d < p_n`. Since `P(n)` is positive, `d = 0` is ineligible. For `1 ≤ d < p_n`, divisibility is equivalent to squarefreeness: all prime factors of `d` are among the first `n` primes and each occurs exactly once in the primorial. The C sieve therefore visits every eligible denominator in ascending order until its first probable-prime hit. All reported differences are positive and agree with the signed subtraction in the statement. The source tree was `3232ab30ecb22c139cfa0421e7a9b2a5b647c517`, with statement Git blob `65e648b38cb5347fe5dc297540c8b302bac54573`. [OEIS A401609](https://oeis.org/A401609)

The completed `verify.py` run regenerated the primes by trial division and checked the exact primorial, divisor, squarefree rank, difference bit length, and base-3 Fermat congruence for each row. Its output requires complete coverage and unique indices. My independent review inspected this code and reconciled the output bytes by row. A passing Fermat congruence admits pseudoprimes. The Python check does not replay GMP’s rejections for earlier denominators. Under GMP 6.3.0 the argument `24` requests Baillie–PSW with zero additional Miller–Rabin rounds. [GMP 6.3.0 manual](https://gmplib.org/manual/Number-Theoretic-Functions)

## Lean compilation receipt

I compiled the packet copy of `FermatWitness.lean` with the pinned release and observed exit status 0. The same file previously compiled before and after optional toolchain files were removed. `FermatWitness.rejects_sound` proves only the modular inequality for a rejected base. The helper omits the formal bridge through Fermat’s theorem to the registered `Nat.Prime` predicate, so this review claims neither a non-primality theorem for a candidate in the A401609 statement nor a proof of A401609. Its two `decide +kernel` examples reject 91 and retain 97. This run checks a reusable compositeness test. No instance in the 125-row table was certified prime by Lean. The captured compiler output is reproduced below.

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
'FermatWitness.rejects_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

| File | SHA-256 |
| --- | --- |
| `FermatWitness.lean` | `4435d314ce336b4b6b1a2ca0029e7b94b6b081a0eab6ff31ceee6191b6e82a42` |
| `search.c` | `6d0a7ff19e3bbc017f547466aa603c7afffd15bcd94c98b9fbc808f1b84b29da` |
| `verify.py` | `157ac2c5c0533d68b2226430a34ef4be1ccca863f18f90a0a1cfb4049062401f` |
| `witnesses.csv` | `8e03d83445c756257b8a1e896b45fd4f086abc5475328a5761c2772fd4b6d8d1` |
