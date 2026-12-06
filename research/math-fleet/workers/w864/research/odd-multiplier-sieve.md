# Prime-power removal for odd quartic candidates

Suppose k>1 is odd and 3^(k^4)=1 modulo N=k^4+1. Write M=N/2; this is an odd integer greater than 1 since k^4=1 mod 16. Each odd p|M has ord_p(k)=8. The order of 3 modulo p is odd since it divides k^4; thus 3 is a quadratic residue. Quadratic reciprocity gives p=1 mod 24 (among p=1 mod 8 only p=1 mod 24 allows (3/p)=1). In particular k cannot be a multiple of 3, since then M=2 mod 3.

Let l be any prime divisor of k and write k=u*l^a with gcd(u,l)=1. For 1<=j<=4a form D_j by taking the full p^v||M for the primes with v_l(ord_{p^v}(3))<j. Such orders divide u^4*l^(j-1). All complementary p are 1 mod l^j: their orders divide p^(v-1)(p-1), and p cannot equal l. Consequently

    D_j | (3^(u^4*l^(j-1))-1)/2,   2D_j=1 mod l^j,   D_j|D_{j+1}.

Every prime divisor of D_j is 1 mod 24. In fact D_j is the gcd of M with the integer on the right. For a prime excluded at level j, reduction from p^v to p has a kernel of p-power order, so v_l(ord_p(3)) remains at least j and p cannot divide 3^(u^4*l^(j-1))-1. For an included prime the entire power belongs. Dividing by 2 makes no difference as M is odd.

At j=1, D_1>1, and l divides 2D_1-1. Thus for each fixed odd u only finitely many primes l can occur, however large the exponent a is. For u=1 the only possible divisor D_1 is 1, excluding every odd prime power k, including powers of 3. The case k=1 gives the prime N=2.

## The u=5 specialization

The complete factorization of (3^625−1)/2 has exactly one prime factor congruent to 1 modulo 24, namely P=391632555001 with multiplicity one. Its thirteen factors with multiplicity multiply back to the stated integer. Exact elliptic point-order certificates and direct trial division verify their primality. The source factor table is https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt . The independent verifier, signed curve traces, point coordinates, orders, and leaf receipts are in arithmetic/elliptic-prime-certificates. Run node arithmetic/elliptic-prime-certificates/replay.js from the worker directory.

Then D_1=P and l must be 11 or 71205919091, the two prime factors of 2P-1 (exhaustive trial division). Yet P|k^4+1 would require l^(4a)=-5^(-4) mod P. With E=32636046250, the left side raised to E is 1 for either l and any a, while (-5^(-4))^E is 359228959148 mod P. Hence no odd k=5*l^a can be a witness at any exponent a>=1. The case l=5 follows directly from prime-power removal. The attached program computes these residues and certifies the small factorization by trial division.

Exact member data:
{"D":"391632555001","E":"32636046250","target":"626612088","results":[{"prime":"11","multiplicity":1,"lhs":"1","rhs":"359228959148"},{"prime":"71205919091","multiplicity":1,"lhs":"1","rhs":"359228959148"}]}
