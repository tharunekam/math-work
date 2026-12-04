# Assigned H1 divisor search: q = 9473, 9497, 9833

This directory records computational searches and arithmetic certificate candidates only. It contains no completed Lean theorem or accepted official checker receipt.

## Bounded progression search

`search.c`, compiled with `gcc -O3 -std=c11 -Wall -Wextra`, searches only `r = 4*q*t + 1` in inclusive positive t ranges. It selects r congruent to 2 modulo 3 and not divisible by 5. A segmented sieve removes only numbers divisible by a prime p ≤ 10000 for which `2^(2*q) mod p != p-1`; such p cannot divide a valid r because r would divide `2^(2*q)+1`. Multiples of 5 are excluded by the requested criterion. Every surviving candidate is checked by modular exponentiation using exact unsigned 128-bit intermediate multiplication, with r bounded below 2^64. No primality claim about r is required.

The two contiguous receipts per q cover t = 1 through 10000000000 inclusive. They found no witness. This is completeness within that progression and bound only; it is not a nonexistence result for arbitrary divisors. `bounded-search-summary.json` gives the exact bounds, counts, duration, and source hash. Python independently rechecks every returned positive certificate before accepting it.

## Read-only known factors

`factordb-<q>.json` records the complete classic FactorDB API answer for `2^(2*q)+1`. Local integer multiplication rechecked the full product. For each small factor, local modular exponentiation verifies the divisor relation independently of the database. The database’s primality labels are not treated as Lean certificates.

No known non5 factor directly meets r ≡ 2 mod 3. q9473 has the known factor 1482388249878475515955261; q9833 has 850869157 and 2715677941. q9497 has no known small non5 factor in that snapshot. `aur-cofactors.json` records the exact remaining Aurifeuillian cofactors after removing all known small factors; the six decimal inputs are in `aur-q*-*.txt`.

## Successor certificates for an alternative proof

The locally verified factorizations in `successor-chains.json` provide the following useful starting chains:

- q9473: s = 1482388249878475515955261, and s+1 = 2*13^3*26881*25169*498643921907. In particular, 13^3 divides s+1, and the prime 25169 is congruent to 2 modulo 3.
- q9833: s = 850869157, and s+1 = 2*239*1780061, with 239 congruent to 2 modulo 3.
- q9833 alternatively: s = 2715677941, and s+1 = 2*19*23*3107183, with 23 congruent to 2 modulo 3.

These chains require appropriate mathematical propagation lemmas and formal primality certificates before use in the target proof. They are not direct r witnesses for the supplied criterion.

## Valid collision certificate and current formal source

For q9833, choose the known initial prime s = 2715677941 and its successor prime u = 3107183. The prime 19 divides both s+1 and u+1. The canonical `facts` uniqueness property therefore forces s=u after both are propagated into P, contradicting their distinct values. `q9833-successor-collision.json` records each arithmetic check. The source candidate is `../Chain9833.lean`, theorem `OMA.W35.w35_k_q9833`; it has no placeholder proof tokens but has not yet been compiled. An arbitrary prime congruent to 2 modulo 3 later in a successor chain is not by itself a contradiction: the repeated source collision is essential here.

## q9497 extended search

`search_successor.c` additionally checked the r congruent to 1 modulo 3 progression through t=10000000000, also without a factor. Together with the direct-witness search, this covers both nonzero residue classes of r modulo3 at this bound.

Exact GMP-ECM inputs are the two q9497 Aurifeuillian cofactors. Each run has a command, input hash, timestamp, exit status, elapsed time, and complete raw stdout/stderr. P−1 used non2 bases because 2 has order dividing4q on every input factor and is therefore uninformative once4q divides the exponent. Initial deterministic ECM runs use L seeds9497001–9497032 and M seeds9498001–9498032, B1=50000 and requested B2=5000000. `run_ecm.py` independently checks every reported factor with Python integer divisibility and modular exponentiation, and stops on a proper factor. This is exploratory factoring, not a proof or formal verification receipt.
