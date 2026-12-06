# Adaptive base theorem: ten higher supports in both parities

The live deep-rank-replay.py at 56c26286 establishes nine. We therefore did not repeat the obsolete six-support search. This is a supporting congruence theorem, not A154258.

Retain the exact periods 2D or 6D (nonempty squarefree support D on V={7,11,13,17,19,23,29,31}), arbitrary forbidden residues per odd prime, components of at most five vertices. Every five-component may now have up to TEN supports of size >=3; singleton and pair supports unrestricted. An unrestricted complementary triple is permitted. There is no magnitude bound on covering primes. For each parity there is a common admissible base and an escaping pair of indices.

## New simultaneous obstruction bound

For each singleton prime p, compute the mask of square digits j for which some linear digit i hits the prescribed residue, in each base. For several bases concatenate masks into disjoint blocks before taking unions, using the SAME residue for p in all blocks. Complete blocking of every specified base would require the union to fill every block. Discard dominated masks and recurse on the missing bits; the sum of maxima of remaining intersections is an upper bound on how many missing bits can be filled. Thus the pruning is sound, including when some prime is absent (adding it can only worsen survival). Exact singleton lists are obtained by factoring L_q and L_q^2+3 and checking state periods. The independent JS replay checks 55,800 grid incidences and 22 combined-mask searches. For q29, any two even bases and the two odd bases cannot both be blocked. For q13, (2,0) and (4,0) cannot both be blocked; its other three bases always have a missing square digit. q7 can block at most one of all five; q23 may lose full alphabet only at (4,0). Other singleton digits always have a full alphabet. If a base is blocked, previous exact histogram averaging loses at most one linear digit at q7,13,23,29. Each square digit is selected independently via CRT. This gives one of 48 even or nine odd conservative patterns of base-dependent alphabet sizes. No independence of the choices of residues is required.

## Rank tightening at the unique remaining even obstruction

Using the previous nine-support ranks plus these adaptive masks, 55/56 even tuples and all 56 odd tuples already pass ten-support worst-case positivity. The remaining even tuple is (13,19,23,29,31). Refine exactly its ten triple ranks with AP sieve cutoff J=10,000,000. Exact-period primes divide the respective primitive Lucas quotient N and satisfy p=1 mod 2mD, p=1 or 4 mod 5. The product gcd strips all eligible primes through J (including their powers); the first k+1 eligible tail primes have product exceeding the remaining quotient, so at most k additional factors are possible without any bound on p. This lowers ten ranks, e.g. 622 to 595 for (19,23,29), 1015 to 970 for (23,29,31). The GMP run and independent Python recurrence/segmented-sieve/gcd-block replay passed 20 ranks, 11,297,073 candidates and 5,524 GCD blocks. No probable-prime tests are used.

## Exact allocation inequality

After fixing square digits, each prime forbids at most one linear assignment on its support by odd-order injectivity. For each base use w_S=R_S/product(a_q:q in S). The independent integer matching computation in adaptive-ten-replay.mjs uses the numerator of the previous dependency polynomial: pair-only sum over disjoint pair matchings, minus the ten largest high-support costs w_S L(U-S). All induced <=4 restrictions are positive; support deletion extends this to all subfamilies. Therefore the prior independent-event recurrence gives a lower bound on avoidance when the five-component polynomial is positive. Multiply by the complementary triple's positive bound. For each possible blocked-base pattern choose the base maximizing this product, then take the minimum over patterns and 56 tuples. All products at the maximizing base are positive. The exact minima are 20004995/2766351588 (even) and 19463870/1613705093 (odd). All 56*C(16,10)=448448 ten-support patterns per parity follow from the worst-cost inequality, as do all smaller counts. This solves the simultaneous base issue for ten arbitrary higher supports, including quadruples and the quintuple.

Smaller components are covered because full induced <=4 restrictions are positive at every alphabet in the census; the earlier four-component theorem also applies. No root proof or Lean certification. Eleven remains unresolved; with these exact ranks and adaptive pattern estimates 48 even and 43 odd tuples still fail the worst eleven-support criterion. That is not a real cover.

## Replay

g++ -O3 rank_tenth.cpp -lgmpxx -lgmp -o rank_tenth
./rank_tenth > rank_tenth.log
python3 rank_tenth_verify.py
node adaptive-ten-replay.mjs > adaptive-ten-receipt.json

Source/log SHA256 from actual local executions:
a19c49ac36babf78513edb03c47a5a7ef77fe338984b1359a25fcd48902f182b  rank_tenth.cpp
28f089b901d06d2a3eb16abd719128dfd4d41078dd4170f2eb73052df32688ee  rank_tenth.log
bac25c4baa35393a53623e41cd45dd0531ac2a9eb3f08fe8e7a8b90c1a0  rank_tenth_verify.py
b0f03da2b3db47fe18b4ab3a1b63da7edd2c4c215ae75c5f3d3deada54a4a930  rank_tenth_verify.log

The original conjecture still needs a prime at every input, not merely an escape from this finite prime family.
