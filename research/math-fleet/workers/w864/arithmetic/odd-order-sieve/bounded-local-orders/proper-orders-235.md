# Extending the proper-order cofactor classification through 235

The complete cyclotomic-factor ledger supplies 49 eligible odd primes through multiplicative order 235. The adaptive meet-in-the-middle enumerator accounts for all 562949953421312 subsets. Run the same executable and driver used at 220, passing 235 with each of the two orderings. Their canonical modulus lists and integer fourth-root comparisons agree.

Exactly one nonempty product passes the base-three Fermat congruence after multiplication by two, namely 4575029719019716657888237574346351223346. Its predecessor lies strictly between the fourth powers of 8224291214 and 8224291215. If the full odd-parameter modulus has all local orders at most 235, this excludes it. If only its proper local orders are bounded by 235, the factor obtained by removing the primes at full order is exactly the same A as in proper-local-orders.md. Consequently its global order lies in the same 64-element list and the joint parameter exclusion through 10^46 in proper-parameter-range.md carries over unchanged. This covers unbounded multiplicity at the full order, subject to the original Fermat condition.

Run `g++ -std=c++17 -O3 search.cpp -o /tmp/ord-bound`, `python3 classify.py 235 /tmp/ord-bound` and `python3 classify.py 235 /tmp/ord-bound --alternate`.
