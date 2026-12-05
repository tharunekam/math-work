# All positive Sadowski-family square inputs through one million

The 100,000-input proof in the sibling Sadowski packet extends to $1\le x\le1{,}000{,}000$. The fifteen occurrences over every positive Pell parameter are these.

| $t$ | All positive square inputs through 1,000,000 |
| ---: | --- |
| 4 | 4, 8, 17, 89 |
| 47 | 47, 89, 189, 911 |
| 9,932 | 9,932, 18,704, 39,729, 189,881 |
| 100,831 | 100,831, 189,881, 403,325 |
| Every other positive Pell parameter | None |

All fifteen are Sadowski's known marks. For the fifteen rows, the same denominator-free short integral models yield $|A|<10^{40}$ and $0<|\Delta|<10^{120}$. In Hajdu–Herendi's Theorem 1 these imply $c_1<(32/3)10^{60}200^4<10^{71}$ and $c_2<10^{88}$. Thus $j<\log X<5\cdot10^{64}10^{71}\cdot213(10^{71}+264)<10^{210}$.

The independently replayed lift leaves $j\equiv j_0\pmod M$ with $M>10^{210}$ for all fifteen rows, forcing $j=j_0$. The original Pell seed descent, the integral model and the height theorem appear in the [100,000-input proof](../sadowski-index/AllIndices.md). This result applies to every positive parameter of this family. The original problem permits inputs above one million and other families.

The Python sieve and the independent C++ scan found the same eight input/index pairs for seed $(4,27)$ and seven for seed $(47,274)$. The index checker verified every period closure and every modular exclusion from the compact certificates. Run `sh reproduce.sh` here with the sibling packet present to regenerate and compare the artifacts. [Independent seed replay](replay.log) · [Complete lift checks](check-lift.log) · [Integral height models](height-models.json) · [Compact certificates](singleton-certificates.json).
