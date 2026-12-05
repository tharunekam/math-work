# Integer inputs with first slope 1

The finite census covers every (1,b,c) with 2 ≤ b ≤ 4096 and b < c ≤ 10^9 at every integer input 1 ≤ x ≤ 16384. It counts all incidences. The ledger records all the inputs of each model with at least three in this window. Summaries aggregate models with fewer hits. The interval has no requirement on the positions of its first two inputs. Earlier cube, twelve-anchor and nonunit-slope results use different restrictions; some individual curves, including published controls, are shared.

For the two integers A=x+1 and D=bx+1, let q(n) be the largest positive integer with q(n)^2 dividing n. Write i=A/q(A)^2, j=D/q(D)^2, g=gcd(i,j), k=(i/g)(j/g), and v=q(A)q(D)g. Then AD=kv², k is squarefree, and the cubic is a square exactly when cx+1=kz² for a positive integer z. Since AD≡1 modulo x, both k and v are units for x>1. Thus the permissible z are precisely v times the square roots of 1 modulo x, modulo x. The single residue for x=1 works as well. The bounds on c give exact square-root bounds on z and each progression contributes each model once. The distinguished coefficient c=b+1+bx always works. Its marks are counted separately and restored when decoding each row; a triple with only that type of mark cannot have two marks. The square-part sieve multiplies q(n) by p once for each p^(2e) dividing n.

The small audit independently multiplies every cubic in its box and takes an integer square root, verifying all reported incidences and every mark of every retained model. The full audit separately checks the 4,095 regular counts and each retained mark by direct multiplication. The projection also checks equality with the entire small-input list for each retained model it completes.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -o census census.cpp
./census 40 100 1600 3 > small.tsv
python3 audit.py small.tsv 40 100 1600 3 --brute > small.json
./census 4096 16384 1000000000 3 > full.tsv
python3 audit.py full.tsv 4096 16384 1000000000 3 > full.json
python3 project.py full.tsv projection.jsonl 100 16384
```

Each M row gives b, c, then all x. Each B row gives b, the count of nondistinguished incidences, the count of distinguished incidences and the number of retained models. The raw compressed census expands to the SHA-256 in full.json. The Pell calculation uses the exact archived sibling signature/prerequisites sources.
