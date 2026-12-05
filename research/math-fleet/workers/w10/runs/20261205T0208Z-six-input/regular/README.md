# Regular models above a trillion

Set c=a+b+abq. At x=q the equality (aq+1)(bq+1)=cq+1 guarantees a square. We searched 10≤a≤30, a<b≤90 and 10^12<c≤10^14, with additional inputs x in [4,160]. For fixed a,b,x and k the squarefree kernel of (ax+1)(bx+1), write cx+1=ku². The regular coefficient condition gives ku² ≡ 1+(a+b)x modulo abx. The search divides out gcd(k,abx), enumerates every square root modulo the remaining modulus, and recovers each c from a bounded arithmetic progression. The small audit independently enumerates every regular c in its box.

The 1,470 coefficient pairs gave 160,335,758 regular triples with at least one small input besides q. Exactly 688 had two such inputs. All 688 were then projected through x≤10^80. Each has exactly its three known inputs in that range. All cubic ordinates were independently squared. The full compressed per-pair and per-triple ledgers and their hashes are included.

```sh
python3 progression.py 10 12 18 1 48 24001 1000000 audit.jsonl --audit
python3 progression.py 10 30 90 4 160 1000000000001 100000000000000 high.jsonl
python3 follow.py
```

The first stage imports the adjacent incidence/kernel sieve. The second stage uses the exact sibling Pell projection, factoring its two coefficient differences separately before adding their exponents. This preserves the set of candidate squarefree divisors.
