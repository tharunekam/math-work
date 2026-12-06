# Two new complete pair-support rank factorizations

The sixteen-support checkpoint 9a119828 is the baseline. The prior (11,13) exact period 6D rank cap 5 decreases to 3; (11,31) exact period 2D cap 8 decreases to 4. These bounds are unconditional in the prime magnitude and compatible with the earlier conditioned two-phase theorem. No new support-count exclusion is claimed until its optimization is replayed with these caps.

For n>2, let A divide n-1 and B divide n+1, with known factorizations. For each prime power q^e in A, a Fermat witness with a^(n-1)=1 mod n and gcd(a^((n-1)/q)-1,n)=1 forces q^e | r-1 for every prime divisor r of n. For B use one Lucas sequence U_k(P,Q), with gcd(2Q(P^2-4Q),n)=1, U_(n+1)=0 mod n and gcd(U_((n+1)/q),n)=1 for each q|B. Over F_(r^2), the distinct nonzero characteristic roots have ratio of order dividing r-1 if split, or r+1 if interchanged by Frobenius. The order divides n+1, but not (n+1)/q. Thus B divides either r-1 or r+1. Every possible r lies in one of the two CRT classes r=1 mod A, r=+/-1 mod B. If both classes have no representative in [2,floor(sqrt(n))], n is prime. Inconsistent classes can be discarded. The certificate checks these conditions recursively, beginning at 2. All Lucas tests are exact modular doubling in the verifier, independent of matrix-power generation.

For the two pair rows, the primitive Lucas quotient (and for m=3 the ratio of the m=3 and m=1 quotients) is reconstructed by direct integer recurrence. The exact product of the seven recursively certified prime factors equals the two quotients respectively. Thus the prior unbounded rank lemma now gives caps 3 and 4. No reliance on probable-prime predicates in the replay.

Replay: python verify_mixed_pairs.py. Local stdout:
```
[11, 13] 3 5 -> 3
[11, 31] 1 8 -> 4
exact mixed certificates 44 complete quotient rows 2
```
SHA256: pair_cert_min.json 75fcfba9edd07c3ab7eb6b9145590abbe9550678e76846a9f2963213f18b966e; verify_mixed_pairs.py a931d45283c22bedee24e7aae41f7916e0d5718a548d13416d181b1f55c460d1.

Root A154258 remains OPEN, no kernel or root PR claim. 56 pair-period modular screens at J=2000000 (13,104,768 tested candidates) produced identical Fibonacci/Lucas outputs but no cap improvement by the tail-product bound alone; exact mixed certificates are the actual improvement. Existing generation-four lease and prior handoff preserved. 
