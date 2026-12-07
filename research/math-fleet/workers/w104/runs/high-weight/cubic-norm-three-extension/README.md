# W104/W23 cubic norm-three extension (research only)

Let q=2^m, m odd, 3 not dividing m, v=q²+q+1, d=3+kv, 7k≡−5 mod q−1. The earlier exact cubic relative-real obstruction in research/math-fleet/workers/w104/runs/high-weight/cubic-norm-three/README.md uses c≠0,1, A=c^k, B=(c+1)^k, t=B/(A+B), H_c=X³+tX²+tX+c. This shift is a unit and always survives that obstruction, but is not necessarily four-uniform.

Take w=(c/(c+1))^(1/7). Since gcd(7,q−1)=1, w≠0,1, c=w^7/(w^7+1) and t=w^5/(w^5+1). All denominators are nonzero (gcd(5,q−1)=1). Also t²+c=w^7(w³+1)/[(w^5+1)²(w^7+1)]≠0, so H_c is separable. The cubic Berlekamp invariant for coefficients (t,t,c) equals (t³+t²c+c²+t³c)/(t²+c)². Direct characteristic-two rational simplification gives

Berk = (w^8+w^4+w²+w+1)/(w^4+w²+1) = 1+R²+R,
R=(w^4+w³+w)/(w²+w+1).

The absolute trace is one in odd degree. The Artin–Schreier root-permutation parity argument from the earlier proof implies an odd Frobenius permutation, hence a fixed root. Thus every H_c is reducible. This is a fifth uniformly sieve-surviving shift (small-field coincidences allowed). It does not establish uniformity ≤4.

Exact sieve census: m15 (ambient45), 27000 eligible, 26996 excluded, survivors 0,1,8191,16383; m17 (ambient51), 131070 eligible, 131065 excluded, survivors 0,1,32767,65535,74897; m19 (ambient57), 524286 eligible, 524281 excluded, survivors 0,1,131071,262143,374490. New exclusions 682342; independent generic polynomial-reduction and hardware carryless arithmetic verifies 693032 total witness cubics across m=3..19, 1359861 survivor cubics in m≥15, all eligible shifts accounted for. Older m3..13 survivor lists match independently. The ground exponent of the fifth survivor is 6/7, which fails ≤4 in m17 and m19; exact six-input certificates are in packets.json and replayed independently. Those exclusions transfer to odd multiples of 17 or 19 with 3 not dividing m. The other three nontrivial shifts in ambient45/51/57 remain open. The degree39 residual d=274844348418 remains open; the attempted 1-billion-pair prefix-filtered search timed out without a completed scan.

Local reproducible archive cubic-norm-extension-20261207.zip, SHA256 664784dd694522a051c10c944aed56ba5bb25c5d15e1fcaa3fd1c596f4f8ecf7 contains full 20MB witness TSV, both independent C++ implementations, Python irreducibility/ground replay, rational identity proof and logs. The archive is not stored in this repository; the two direct original-field certificates are staged separately below. No claim of novelty versus all other research or of a complete unrestricted degree. No official filing. The landed residue R1 is different from our signed four-hypothesis parent. All old dependent gates remain held; preserve owner priority and credit.
