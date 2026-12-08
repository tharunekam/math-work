# Independent H2 prime-square shell extension

For each prime m in [2000001,2100000] and each admissible shift a = F_i+F_j^2 <= 2m (i,j>=2 and at least one Fibonacci value odd), there is an odd prime p != m^2 and an admissible shift b with p+b=m^2+a. Since m^2+a < (m+1)^2, this is precisely the restriction of the H2 premise in the submitted prime-square reduction to these prime roots. The prime p automatically satisfies the small-divisor condition. No unbounded conclusion or Lean acceptance is claimed.

The discovery searches shifts in increasing absolute distance from a. For every recorded p, the second program constructs a complete Lucas certificate: factor p-1, recursively prove every prime divisor q, find a base g with g^(p-1)=1 mod p and gcd(g^((p-1)/q)-1,p)=1 for every q. These conditions imply that for every prime divisor ell of p the order of g mod ell is p-1, hence p-1 divides ell-1 and ell>=p. Thus p is prime. The independent GMP verifier checks all products, powers, gcds, and dependencies in order, enumerates prime roots by Eratosthenes and reconstructs the set of admissible offsets with reversed loop nesting. It confirms every input has exactly one verified row. The search's Miller-Rabin test is not a trusted premise of this proof.

The absolute displacement bound is 9,201,392. At m=2086571, n=4353778567139, the prime 4353769336649 with indices (35,10) attains the distance; direct trial division proves every closer eligible odd residual other than m^2 composite. This falsifies extending the previously finite 6,488,580 absolute bound beyond its stated domain. It is not a counterexample to the original conjecture.

Reproduce on 64-bit Linux with C++17 and GMP; do not compile with NDEBUG, as the verifier uses assertions:

```sh
set -euo pipefail
g++ -O3 -std=c++17 scan.cpp -o scan
g++ -O3 -std=c++17 cert.cpp -o cert
g++ -O3 -std=c++17 verify.cpp -lgmpxx -lgmp -o verify
./scan 2000001 2100000 witnesses.txt | tee scan.log
./cert witnesses.txt lucas.txt | tee cert.log
./verify 2000001 2100000 witnesses.txt lucas.txt | tee verify.log
sha256sum scan.cpp cert.cpp verify.cpp witnesses.txt lucas.txt
```

The raw witness and Lucas tables are approximately 192 MB uncompressed, generated deterministically. Their hashes are pinned in receipt.json. Full native Lean formalization is outstanding.
