# Exact finite center-only observation deadlines

For each `n` in {8, 9}, the table stores the earliest ending age of each history/east pair at the singleton center. At ending age `t`, the observed history comprises the center values at `t-n,...,t-1`; the east observation is at position +1 and time `t`. Chronological history bits are encoded least significant first. The table lists every allowed pair from the independent finite-cone analysis and omits every forbidden pair.

| Earlier center readings | Pairs | Last new pair at age | Chronological history | Eastern bit | Penultimate discovery |
| --- | --- | --- | --- | --- | --- |
| 8 | 506 | 101,072 | `00000001` | black | 101,071 |
| 9 | 1,002 | 456,997 | `000000111` | black | 296,415 |

Run `python3 center_scan.py` to compare two exact singleton evolutions against every stored first age. One packs the full row relative to its moving western edge. The second advances two separately indexed half-lines, exchanging their immediate neighbors at the center at every tick. Both methods agree on all first ages from time zero through 456,997. The two encodings were also evaluated independently in JavaScript using arbitrary-precision integers. The records are finite computations. The center-only deadlines at lengths eight and nine have no Lean checker receipt yet.
