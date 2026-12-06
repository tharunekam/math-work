# Fixed and moving inputs on regular D(1)-pair models

The fixed-height pencil in the preceding construction has parameters odd h≥3, m≥0 and j=(h−1)/2+h³m+ka. For h≤51, m≤24 and −64≤k≤64, all 80,625 indexed models were tested at every x from 1 through 8,192. All 80,625 fixed inputs h² passed the residue filters. Exactly four other ordered occurrences passed; each was a previously constructed positive input. This covers 660,480,000 ordered model/input positions.

For odd h≤39, m≤16 and −32≤k≤32, 20,995 indexed models were tested against both shifted square-root coordinates in ShiftedLadderRoots.md, with i=floor(j/2)−1, floor(j/2) or floor(j/2)+1 and ℓ=±1,…,±8. This covers 2,015,520 moving positions. Ten surviving occurrences reproduce previously constructed positive inputs and four give zero. Each survivor was checked exactly. The height residues use the signed Pell matrices. The coefficient residues use an independent affine recurrence modulo ph so that division of wⱼ by h is exact. There are 135 direct comparisons of both roots and the primitive third coefficient, and positive controls recover the original 666 and 145 square roots. Run `node verify-fixed-height-shifts.mjs` for the complete JSON record.

The prior broad D(1)-quadruple census chose raw first coefficient at most 48, second at most 8,000, both signs, every pair of a deduplicated regular quadruple, both extension directions and extension indices 1,2. There were 49,929 primitive coefficient triples. Exactly 499 had at least three distinct inputs among the constructed marks and all x≤16,384. Each of those 499 was then searched through x≤10^500, with the following distribution.

| Positive inputs through 10^500 | Coefficient triples |
| --- | ---: |
| 3 | 476 |
| 4 | 22 |
| 5 | 1 |

The unique five is the published (5,24,3749) at 1,7,31,145,3432. The 499 rows cover 497,984 square classes, 223,343 locally viable classes, and 275,180 projected input occurrences. Every one of the 1,521 reported input occurrences passes direct substitution.

For a primitive triple (a,b,c) and a square value, the squarefree kernel d of 1+cx also belongs to (1+ax)(1+bx). Every prime dividing d therefore divides c−a or c−b. The replay factors both differences exactly, enumerates their squarefree products, applies necessary local tests and reduces the surviving (1+ax)(1+bx)=d y² to H²−D V²=(b−a)² with H=2abx+a+b. For a primitive solution after dividing by gcd(H,V), its congruence root modulo the squared reduced right-hand parameter and Legendre's continued-fraction criterion enumerate all bounded V. The split D=1 case uses the finite factor pairs. Every recovered input must pass the original three-factor integer square test. The JSON rows give the coefficients, sorted inputs, number of square classes, locally viable classes and tested projections in that order. Run `node verify-deep-499.mjs 0 499` to regenerate the source and independently project every row, or select a half-open subinterval.

All finite search conclusions use the specified bounds. The all-index finiteness theorem concerns each fixed shifted-ladder diagonal and gives no effective last index.
