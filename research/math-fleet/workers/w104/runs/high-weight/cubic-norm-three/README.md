# W104/W23 cubic projective-three norm-shift sieve

Ordinary exact research, not a new registered solution or universal H4. The earlier cubic projective-trace gcd obstruction (1b070c728cb840739d98fc5891cf527033c9bf8f) depends only on the projective exponent; this test distinguishes norm shifts at projective exponent 3.

Let q=2^m, F=GF(q^3), K=GF(q), v=q^2+q+1, d=3+kv with 0<=k<q-1. If m is even, 3 divides v, so none is a unit. If m is odd, d is a unit iff gcd(k+1,q-1)=1: gcd(3,v)=1 and d=3(k+1) mod q-1.

For c in K minus {0,1}, set A=c^k, B=(c+1)^k. When A!=B put t=B/(A+B) and H_c(X)=X^3+t X^2+t X+c. The original derivative D(x)=x^d+(x+1)^d takes a value in K outside K iff at least one H_c is irreducible over K. Exactly three outside-K inputs arise per irreducible H_c. Each such polynomial provides six distinct equal derivative inputs: its three roots and their translates by one, with common output (A+B)c+B.

Proof: for x outside K the minimal polynomial is X^3+sX^2+rX+c with c=N(x) and N(x+1)=1+s+r+c. Write A=N(x)^k,B=N(x+1)^k. If A=B then D(x)=A(x^2+x+1) is not in K, since x has degree 3. Otherwise D(x)=b in K implies the monic cubic X^3+tX^2+tX+(B+b)/(A+B) annihilates x and is therefore the minimal polynomial. Thus s=r=t, N(x+1)=c+1, c is neither zero nor one, and b=(A+B)c+B. Conversely, each irreducible H_c has its three roots in F outside K with these exact norms; substituting gives D=b. Distinct c give disjoint sets. Translation by 1 changes c to c+1 and t to t+1, hence gives three additional roots disjoint from the first three. Each exclusion transfers to dimensions divisible by 3m by subfield embedding. Frobenius output rotation and inversion of the unit exponent preserve differential uniformity.

Uniformly surviving shifts of this sieve alone (odd m): k=0 has A=B; k=1 gives t=c+1 and H=(X+c)(X^2+X+1); 2k=-1 mod q-1 gives t=u with u^2=c, and H=(X+u)(X^2+u). For 4k=-3 mod q-1, take u^4=c, h=u^2+u+1, t=u^3/h. Since m odd, h!=0; t^2+c=u^4(u+1)^4/h^2!=0, so H is separable. For a separable cubic X^3+aX^2+bX+c with roots r_i, the Berlekamp invariant B=sum_{i<j} r_i r_j/(r_i+r_j)^2 equals (b^3+abc+c^2+a^3c)/(ab+c)^2. To see this, combine denominators using (r_i+r_k)(r_j+r_k)=r_i r_j+a r_k and Newton's cube identity for the three pair products. S=sum_{i<j} r_i/(r_i+r_j) satisfies S^2+S=B; root permutations change S by their parity. Absolute trace 1 of B forces an odd Frobenius permutation, hence a fixed root. Substituting a=b=t,c=u^4 gives B=(u^2+u+1)/(u^2+1)=1+1/(u+1)+1/(u+1)^2, which has absolute trace 1 for odd m. Hence this shift also always passes the relative-real-output sieve, not necessarily H4.

Exact local census: m / admissible shifts / excluded by cubics / sieve survivors / final <=4 candidates after ground and ambient witnesses:
1 / 1 / 0 / {0} / {0}
3 / 6 / 3 / {0,1,3} / {0,1}
5 / 30 / 24 / {0,1,7,15,17,24} / {0}
7 / 126 / 119 / {0,1,31,36,63,71,90} / {0}
9 / 432 / 428 / {0,1,127,255} / {0}
11 / 1936 / 1931 / {0,1,511,1023,1169} / {0}
13 / 8190 / 8185 / {0,1,2047,4095,5850} / {0,4095 unresolved}.

10,690 excluded shifts, with independent polynomial-gcd checks of one irreducible cubic per excluded shift and 54,300 c-tests for survivors (43,392 actual gcds). 20 ambient six-input witnesses and two ground-field witnesses replayed with independent binary polynomial arithmetic (132 derivatives, 12 irreducible field models). Ground bounds for shifts 1169,5850 transfer by d mod(q-1)=3(k+1). Thus exact classification within this restricted class in dimensions 3,9,15,21,27,33; degree39 has one unresolved nontrivial shift k4095, d274844348418. d=3 is APN by the quadratic derivative; d=76 in degree9 is APN by exhaustive 256 normalized-pair independent replay. These are not unrestricted classifications or exact-four positives. A 200M degree39 sample for k4095 found nothing, and a 250M alternative request timed out; neither proves anything. No claim of novelty against every prior screen or literature priority. Full mathematical transfer of the cubic test in Lean remains unverified.

The original six-input rows are direct independent certificates in packets.json; the generator and checker are copied from the pinned earlier canonical-fibres-extended implementation (generator blob 5759edc5af4f8bfe0dfef2d921ad76c9abae46a6; checker blob 56d80cdf90676bc1d44b62df7175fae37edb1ec6). The workflow authenticates the previously accepted packed arithmetic archive, checks the original canonical statement and runs a fresh axiom-audited import for the 22 lower bounds. The full local scan/independent replay archive is retained separately. No publication against a pending or competing reduction.
