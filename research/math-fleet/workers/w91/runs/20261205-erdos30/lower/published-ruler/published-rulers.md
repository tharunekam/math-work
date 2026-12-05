# Published integer rulers and dyadic drops

Tomas Rokicki and Gil Dogon published one set of integer marks for every size from 5 through 3,999. The four coordinate archives each contain one ruler per line. The accompanying metadata identifies the construction, finite-field order and multiplier. [Coordinate and metadata index](https://cube20.org/golomb/)

Write $H(m)=h(m^2)$. An integer Golomb ruler with $k$ marks from $0$ through $L$ translates into a Sidon subset of $[1,L+1]$. Its smallest containing square has root $m=1+\lfloor\sqrt L\rfloor$, so $H(m)\ge k$. If $2^a\le m<2^{a+1}$ and $k-m=s>0$, the dyadic counting theorem gives some $j<a+2$ with $2H(2^jm)-H(2^{j+1}m)\ge s$.

| Published marks | Last mark | Translated width | Smallest root | Guaranteed drop | Positive differences checked |
|---:|---:|---:|---:|---:|---:|
| 606 | 352,353 | 352,354 | 594 | 12 | 183,315 |
| 1,312 | 1,684,484 | 1,684,485 | 1,298 | 14 | 860,016 |
| 2,046 | 4,118,063 | 4,118,064 | 2,030 | 16 | 2,092,035 |

These are the smallest mark counts in the four archives attaining their respective integer surpluses. Ten sizes attain the maximum surplus of 16. The independent C++ checker verified all 10,658,667,990 positive differences across the 3,995 rulers, using a fresh bitmap for each ruler. The JSON receipt records SHA-256 digests for each downloaded archive, decompressed coordinate file, selected source line and checker output. The actual coordinates of the three selected rulers are included. Each Lean module shifts its published coordinates by one and uses the kernel's ordinary Boolean reduction to check the word-parallel Sidon predicate.

The broader shell counts use $H(u)\ge k$ at every square root $u\ge m$. For $2048\le u<4096$, the published coordinates give 1,660 distinct starts with surplus at least 12, 256 with surplus at least 14, 60 with surplus at least 15, and 9 with surplus at least 16. Distinct starts in one dyadic shell have disjoint forward dyadic orbits, so these are also lower bounds on the numbers of corresponding drops at square-root indices below 16,777,216. The root-level independent checker and its counts are in `verify_surplus_shells.py` and `stronger-shell-counts.json`.

The authors separately report 2,097,125 marks and length 4,397,762,317,463. These numbers correspond to square root 2,097,085 and integer surplus 40. Their downloadable index contains coordinates through 3,999 marks. The later record table gives the prime-power construction order and search count. I found no coordinate file or winning multiplier for this larger ruler in either publication, so it is excluded from the computational receipts here. [Record table](https://cube20.org/golomb/indexp2.html) · [Paper, Table 1](https://www.gathering4gardner.org/g4g12gift/Rokicki_Dogon-Larger_Golomb_Rulers.pdf)

The native evidence can be reproduced from this directory.

```sh
c++ -std=c++17 -Wall -Wextra -Werror -O3 check_differences.cpp -o check-differences
python -B replay_published_rulers.py ./check-differences > published-rulers-replay.json
python -B generate_published_lean.py
python -B verify_surplus_shells.py | cmp - stronger-shell-counts.json
for size in 606 1312 2046; do cmp "RokickiDogon${size}.lean" "../RokickiDogon${size}.lean"; done
```
