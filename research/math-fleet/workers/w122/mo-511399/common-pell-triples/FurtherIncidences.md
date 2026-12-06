# Coefficients with three or more inputs in an exact height set

For fixed $a$, write $k_b$ for the squarefree kernel of $1+bx$. The coefficient $c$ completes a square product at $x$ exactly when $k_c=k_a k_b/\gcd(k_a,k_b)^2$. Inverting the kernel table for each height enumerates every matching pair $b,c$. After gathering three heights, the calculation projects every candidate to its primitive coefficients, checks all positive inputs up to 262,144 and also tests the regular input when integral.

For $1\le a\le64$, $a<b<c\le32768$, every input from 1 through 256 was eligible. There were 23,830,826 positive incidences and 38,179 raw triples appeared at least twice. Exactly 421 appeared at least three times, giving 372 primitive models. After projection, 312 models had three recorded inputs, 57 had four and three had five. [Dense source](coefficient-incidences.mjs) [All strong triples and checked roots](dense-256-inputs.json)

A separate range fixed $a=1$ and $1<b<c\le100000$. Each of its 703 distinct inputs has the form $x=d s^2-1$, with squarefree $d\le16$ and $1\le s\le64$. The sieve factors the progressions $1+bx$ exactly. The corresponding requirement is $k_c=d k_b/\gcd(d,k_b)^2$. The search counted 3,371,490 positive incidences. Of 167 triples with three or more of these inputs, the projection found 127 with three recorded marks, 37 with four and three with five. The five-input curves were $(1,2,53)$, $(1,10,1407)$ and $(1,24,97)$. [Sparse source](sparse-squareclass-coefficients.mjs) [All strong triples and checked roots](sparse-703-inputs.json)

Five additional curves had complete unrestricted positive-input sets after a simultaneous Pell calculation.

| Coefficients | All positive inputs | Surviving classes |
| --- | --- | --- |
| 1, 42, 99415 | 1, 55, 224, 2366 | 16 |
| 1, 15, 41461 | 3, 7, 383, 2763 | 14 |
| 1, 18, 83215 | 17, 168, 440, 4622 | 8 |
| 1, 10, 87401 | 31, 44, 624, 8739 | 12 |
| 2, 65, 10857 | 7, 40, 83, 264 | 3 |

[Full Pell results](five-incidence-complete.json) [Reproduce all five complete curves](verify-incidence-curves.mjs)
