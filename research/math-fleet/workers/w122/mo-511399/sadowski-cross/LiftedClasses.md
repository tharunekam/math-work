# Divisibility restrictions at unrestricted donor and receiver indices

Use orbit A for seed $(4,27)$, orbit B for $(47,274)$, receiver index $j$, donor index $k$, and the five original donor sections numbered $0,1,2,3,4$ as in [README.md](README.md). The following are necessary conditions for a transferred mark to give a square on the receiving curve. All indices are unrestricted nonnegative integers.

| Receiver | Donor | Donor section | Necessary divisibility |
| --- | --- | --- | --- |
| A | A | 0, 1, 3 or 4 | $507558808623470483880\mid(k-j)$ |
| A | A | 2 | $16372864794305499480\mid(k-j)$ |
| A | B | 0 or 4 | $77636318760\mid(k+1)$ |
| A | B | 3 | $2406725881560\mid(k+1)$ |

In particular, no two distinct A parameters separated by fewer than 16,372,864,794,305,499,480 indices can transfer a mark that gives a square.

For two A fibers the original [two-index grid](residue-classes.json) forces $k=j+2520n$. For each additional tested prime $q$ coprime to 2520, fix $n=1,\ldots,q-1$ and enumerate every $j\bmod(2520q)$. Every proof prime $p$ has a verified Pell period dividing $2520q$. A quadratic nonresidue for the resulting cubic excludes the whole $(j,n)$ class. If no class survives for a section, then $q\mid n$, hence $2520q\mid(k-j)$. Combine successful moduli by their least common multiple. The analogous B-to-A argument starts at $k=2520n-1$ for the three sections listed. It tests every receiving index $j$ and concludes that $2520q\mid(k+1)$ when all classes fail. A tested modulus with any surviving class contributes no further divisibility.

The certificate records the primes that eliminated residues. Its C++ verifier checks primality, verifies period closure from the independent scalar second-order recurrence, and loops over receiver index first and relative residue second. [Diagonal certificates](diagonal-lifts.json) · [Additional diagonal certificates](diagonal-large.json) · [Refined 31-test](diagonal-31.json) · [B-to-A certificates](column-lifts.json).

To recompute the Python discovery, run the following here.

```sh
python lift_diagonal.py 11 13 17 19 23 29 31 --output diagonal-lifts.json
python lift_diagonal.py 37 41 43 47 53 59 61 --output diagonal-large.json
python lift_diagonal.py 31 --prime-bound 1000000 --output diagonal-31.json
python lift_column.py 11 13 17 19 23 29 31
```

To verify the stored prime sets independently, run these commands.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion lift_check.cpp -o lift_check
python check_lifts.py ./lift_check 0 diagonal-lifts.json diagonal-31.json diagonal-large.json
python check_lifts.py ./lift_check 1 column-lifts.json
```
