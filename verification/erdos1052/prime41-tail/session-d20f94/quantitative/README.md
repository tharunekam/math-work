# Prime sizes in the two remaining small-index cases

Use the original repeated-41 supplier laws in `Repeated41Tail1913Structure.Laws u ordinary`, with half-exponent `u`. Each conclusion below is a conditional theorem about a divisor of this half-exponent.

| Index condition | Distinct prime factors formally forced |
| --- | --- |
| 2657 divides u | At least four ordinary prime factors of 4^2657+1. Each is at least 3,188,431,885 and is 1 modulo 31,884. |
| 2659 divides u | At least four ordinary prime factors of 4^2659+1. Each is at least 3,190,831,909 and is 1 modulo 31,908. |
| Both divide u | A common finite set contains at least ten ordinary prime factors of 4^7064963+1, each at least 3,188,431,885. Two distinct primitive prime factors in that same set are at least 1,017,439,451,557 each and are 1 modulo 84,779,556. |

Consequently the two indices cannot coexist when all ordinary primes are at most one trillion. This conclusion uses the supplier laws alone with the indicated size cap. A particular single index remains possible under those hypotheses.

For the single-index results, extract the multiplicative order of 2 modulo each nonanchor prime factor. The order is 4d. The uniqueness of the ordinary supplier of 3 strengthens the prime progression to 1 modulo 12d. The two finite scans cover the first 100,000 positive multiples in each of these progressions for each d. For the mixed index, a separate exact binary modular-exponentiation check excludes the first 12,000 positive steps in the 84,779,556 progression. Coprimality and the two mixed primitive components give the two distinct large primes in the same set.

The proof is built on the original archived repeated-41 modules and the verified interval and factor results on this shared branch. The sources under `lemmas/` and the replay driver in this directory can be run with the pinned Lean 4.33.1 and Mathlib environment. The compiler and independent kernel receipt for the final module records the five named declarations, commands, source and object SHA-256, stdout, and exits. [Final module and axiom receipt](trillion-primes-native.json)

## Integrated replay

The integrated build reconstructed 56 authenticated historical objects, ran 33 strict native module compiles and 33 separate kernel replays, and audited 61 named declarations. 10 used no axioms. All stages exited zero. The validator accepts Lean's multiline axiom output by splitting on commas and stripping whitespace. [Complete commands, sources, objects, logs and axioms](integrated-native.json)

For a fresh build, run `lake env python3 replay.py SWARM_CHECKOUT SWARM_CHECKOUT/lemmas NEW_BUILD MATHLIB_CHECKOUT` with absolute paths from the pinned Mathlib project and supply the path of this script in place of `replay.py`.
