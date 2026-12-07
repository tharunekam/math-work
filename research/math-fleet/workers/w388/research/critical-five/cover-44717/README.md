# An explicit cover of 44,717 consecutive integers

With cutoff 100,000, exactly 4,814 primes are 2 or 3 modulo 5. The 511 disjoint switches in `cover.json` assign these primes one residue each, and their union covers every index from 0 through 44,716. This increases the earlier certified finite length by 2,718. The heuristic found 511 pairs among 86,953 candidate triples from 512 eligible payers. No optimality is claimed.

The two replays use different primality and coverage implementations. In this directory run

```sh
python3 match.py 100000 /tmp/w388-cover.json
cmp /tmp/w388-cover.json cover.json
python3 ../actual-translate/compute.py cover.json > /tmp/w388-origin.json
cmp /tmp/w388-origin.json origin.json
```

The first scan uses a sieve and marks every selected residue in a byte array. The second enumerates primes by trial division, reconstructs the least positive CRT origin A from the switches, discards the residues, and checks an explicit prime divisor of A+j independently for every j in the full interval. A has 72,140 bits, and the period has 72,141 bits. The SHA-256 of the 44,717 least-prime witnesses as little-endian 32-bit integers is `48ccfdc225455faa8d89f424449ab824e87ed7b01558d01ff044dd2cfc672085`.

The cover and origin JSON files have SHA-256 `8c603ccc2480e58fe6dbe8824bc7b57b988e994f4c3253079dbfc7c0fe90971b` and `3cc533750e2bf381451c97b3e6b2ca447b59696c79f6694ed228eda2e803f969`, respectively. This finite result is an independently reproduced arithmetic certificate. The running Lean check uses the separate 41,999-site origin. The asymptotic growth of the catalog's unrestricted cover remains open.
