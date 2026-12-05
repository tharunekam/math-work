# Odd-index-order injectivity and unbounded star-shaped period exclusions

Target: oeis-a154258. Same W47 generation 3; W09 handoff preserved. This is a local congruence-cover exclusion, not a prime-existence or root result. The 2-trillion numerical and million Lean prefixes are unchanged. This extends the prior reflection/coset slicing method (pair-orbit/REFLECTION-COLLISIONS.md), but uses a restricted index domain to obtain an exact 1/d bound uniformly for all odd-order fibers, and an integer determinant bound to deal with arbitrarily large periods without enumerating or factoring large Fibonacci numbers.

## 1. Odd-order index injection

Let p be an odd prime, T_p the minimal return time of (F_s,F_{s+1}) modulo p, and d_p the largest power of two dividing T_p. The Fibonacci coordinate is injective on s in 0 mod d_p, modulo T_p.

For p != 5 diagonalize the Fibonacci matrix over F_(p^2), with roots alpha,beta satisfying alpha beta=-1. Q^T_p=I, so alpha^T_p=beta^T_p=1. For s a multiple of d_p (necessarily even), F_s=(alpha^s-alpha^(-s))/(alpha-beta), and alpha^s has odd order. The map x -> x-x^(-1) is injective on the odd-order subgroup: equality at x,y gives (x-y)(xy+1)=0 after clearing denominators. The product of two odd-order elements cannot be -1. Equality of alpha^s and alpha^b then gives equality of beta^s and beta^b, hence T_p divides s-b. The exceptional p=5 has T=20 and the five values F_(4j) mod 5 are 0,3,1,4,2, so it too is injective. Alternatively, the earlier exact even-index reflection formula implies this directly: the only possible distinct collision is b=T/2-a, which cannot have both a,b divisible by d_p.

For a finite set P of odd primes let L=lcm(6, all T_p), d=2^v2(L). Restrict the index torus to s=0 mod d, s=1 mod 3, t=0 mod 3 for even input n and t=1 mod 3 for odd n. These are genuine inhabited admissible domains, because 3 does not divide d. They give an odd Fibonacci linear term and respectively even/odd Fibonacci square term. Index representatives >=2 exist by adding L.

For an odd prime q, E=v_q(L), and j>v_q(6), let G={p:v_q(T_p)>=j}. At a point escaping all primes outside G, keep t fixed and vary s through the q^(E-j+1) translates by L/q^(E-j+1). The stride preserves the restricted domain and every outside prime. In a group prime p the first coordinate visits q^(v_q(T_p)-j+1) distinct values equally often, by the injection above. For any specified n mod p, at most the reciprocal of this number of translates can have F_s+F_t^2=n mod p.

Consequently if the sum over G of q^(-[v_q(T_p)-j+1]) is <1, deleting G cannot destroy a covering of this restricted domain: if a point escaped the outside primes, a translate would escape G as well. This applies also after other groups have been deleted. In particular any inclusion-minimal cover of the restricted domain has at least q primes at the top q-adic layer, and q <= its cardinality for q>=5 dividing one of its periods. This is NOT a claim that every q in a minimal cover of the unrestricted domain must appear in the restricted subcover.

## 2. Determinant bound for a one-prime spoke

Fix even B>=2 and an odd prime q>=5 not dividing B. Call a spoke any family of odd primes with T_p | Bq but T_p not dividing B. All have q dividing T_p exactly once. For p != 5, q divides p-1 or p+1. Indeed in the split case the state period divides p-1. In the nonsplit case Frobenius exchanges alpha and beta and alpha^(p+1)=beta^(p+1)=-1, so T_p divides 2(p+1). Thus for q>=7 each spoke prime is in the ordered list 2q-1,2q+1,4q-1,4q+1,... (p=5 only has q=5).

The integer state criterion is p|G_m=gcd(F_m,F_(m+1)-1) iff T_p|m. Every spoke prime divides each entry of Q^(Bq)-I. Since Bq is even, det(Q^(Bq)-I)=2-L_(Bq), with L_m the Lucas number. Thus for k distinct spoke primes, (product p)^2 divides the positive L_(Bq)-2 < phi^(Bq). If k>=q, the first q sorted primes satisfy p_i >= qi-1 >= (q-1)i. Their product is at least (q-1)^q q! > (q(q-1)/3)^q using q! >= (q/e)^q and e<3. This contradicts the determinant bound whenever

    q(q-1) > 3*(13/8)^(B/2)

because phi < 13/8. This proves an unbounded exclusion for every q>=7 satisfying this explicit inequality; no upper bound on p is used.

For the finitely many smaller q (and q=5 separately), compute G=G_(Bq) exactly. The spoke primes are precisely the odd primes dividing G but not G_B. Scan the ordered candidates 2jq +/- 1, handling 5 separately for q=5. Whenever a candidate prime divides G, strip its complete power and count it only if it does not divide G_B. Every possible unexamined spoke prime occurs in the remaining ordered candidate list. If c<q counted primes have been found and the product of the first q-c unexamined candidates (including composites, so a conservative lower bound) exceeds the remaining integer N, the spoke has fewer than q primes. This is sound without factoring N or trusting probable primality. A failed inequality is retained, never treated as an exclusion.

## 3. Unbounded families excluded, both input parities

Let B belong to {2,4,6,8,10,12,14,16,18,20,22,26,30,34,38}. Consider ANY finite set of odd primes whose periods each divide B or Bq for some prime q>=5 with q not dividing B. There is no bound on the number or size of q, or the primes p. No such set covers all admissible index pairs for any choice of n residues. For each spoke the analytic cutoff or the finite exact certificate proves fewer than q primes. Different spokes share no outside q-factor; the restricted-domain deletion lemma removes them one at a time.

The remaining base primes divide G_B. Their complete state periods are:
B=2,4,6,12: none.
B=8: 3 (8).
B=10: 11 (10).
B=14: 29 (14).
B=16: 3 (8),7 (16).
B=18: 19 (18).
B=20: 5 (20),11 (10).
B=22: 199 (22).
B=26: 521 (26).
B=30: 11 (10),31 (30).
B=34: 3571 (34).
B=38: 9349 (38).

The bases with an odd period factor q>=5 have fewer than q primes, and the same deletion lemma removes that layer. For B=18, q=3 and j=2, the sole prime has cost 1/3 and is removable without changing s mod 3. For B=8 or 16, s is a multiple of each base period (all are powers of two), so F_s=0 mod the base primes, even when the full prime set has smaller common 2-primary part than B. Exhaustively check t mod B against every vector of n residues (3 vectors for B=8, 21 for B=16); every vector has some t escaping the base. Since B is a power of two, t's required residue modulo 3 can be set independently. Thus the base cannot cover in either parity.

In particular, for every fixed modulus with odd prime divisors from one of these unbounded families, every residue class of either parity has an admissible shift coprime to its odd radical. This rules out a congruence-cover counterexample construction with such a conductor. It does NOT rule out general conductors, a single counterexample, or establish primality of an individual residual. For a finite P and sufficiently large n one can lift a surviving pair to s,t>=2 with bounded representatives and get a positive odd residual coprime to P; it could still be composite.

## 4. Execution and exact unresolved cases

Run `python3 audit.py > audit.log && python3 replay.py > replay.log`. Both ran locally to exit 0 on 2026-12-05. Independent replay uses a recurrence and Eratosthenes sieve rather than the fast-doubling/trial division of the generator. It audited all 547 finite (B,q) rows over even B=2..48: 521 exclusions, 26 not excluded; additionally 668 odd primes through 5000 and 423726 values on odd-order index orbits. All checks passed. The 26 open rows are:
24: 5,7; 28: 5; 32: 5; 36: 5,7,11; 40: 7,11,13; 42: 5; 44: 5,7,13; 46: 5,7,13; 48: 5,7,11,13,17,19,23,29,37. These include true large spoke counts and product-test resource limits; none constitutes a cover. The finite outputs can be regenerated from the scripts. SHA-256 from local exact execution:
audit.py 333cd1e475bf39ef3c47cafde2fb6f7256e779399933f5a624fbb1b82068ae79
replay.py 156888b8a9ef2725c3d0ae2757846d79cfb8795d46e2cf20779b66e033f9e457
audit.log 25a52dc2331d7a8a183ffb5dafed5bd1a1708b0b7b715fd2d81c8495bfd13e80
replay.log 54813cae366da63483c63a5529d13a9d3d9990215fffacd1b1490b7c3450f486
certificates.json e0d43e566e20a11170e15602f6bb6dbcdfb47dd44e48cd292ad043b36e7005eb

No pinned Lean verdict for this new argument yet; the local environment has no Lean binary. This is a mathematical derivation with exact independently audited integer certificates. No root PR, proof/disproof or numerical coverage promotion. Next attack: allow q^2 spokes or two interacting large odd primes, or determine exact capacity for the unresolved q-spokes using the injective linear coordinate and square-coordinate intersections. Do not resample the already excluded 663-prime family.

Exact remote blobs 5476dd062cf0128402ec825d7b6395fbad1bd8f6 and 9af7f1b3610ce7acf0d99adee0891c73b6b2d21d were reconstructed, both scripts rerun to exit zero, and the two stdout files and certificates.json matched the local originals byte-for-byte. The SHA-256 source digests above bind the replay to the actual committed sources.
