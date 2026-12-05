# Four full zero-phase windows over the field of eight elements

The maximum is **14 marks** in each of the six possible orders of the four 63-site windows. The pooled 16 labels come from the trace-one set and its multiple by five. Each label may appear in either of its pool's two windows, or be omitted. A residue common to both pools gives two independent variables.

| Window order | Optimal assignments |
|---|---:|
| DDEE | 6 |
| DEDE | 49 |
| DEED | 5 |
| EDDE | 39 |
| EDED | 3 |
| EEDD | 1 |

Use the primitive element $X$ in the binary field defined by $X^6+X+1$. The labels $D$ are the exponents $i$ for which $X^i+(X^i)^8=1$. They are $11,21,22,25,37,42,44,50$. Multiplying these labels by five modulo 63 gives $E=\{21,31,42,47,55,59,61,62\}$. The shared residues are 21 and 42. A mark of residue $d$ assigned to the $j$-th zero-based window has position $63j+d$ in $[0,251]$.

For DDEE an optimal ruler is $11,25,37,42,50,85,107,157,173,210,244,248,250,251$. Its 91 positive differences are distinct. Adding one to each coordinate gives an ordinary integer Sidon ruler in $[1,252]$.

The exhaustive search has $3^{16}=43,046,721$ assignments per order before pruning. The Python implementation interleaves pools and refuses a placement as soon as two positive distances agree. Its output includes the full cardinality histogram and a witness for each order. The independent C++ implementation exhausts variables pool by pool and refuses a placement if any two unordered sums agree, including twice a mark. A collision persists in every extension, so these pruning rules preserve all valid assignments. The reported maxima and optimal-assignment counts concern this fixed field generator, these four zero phases, and the one-use rule within each pool.

```sh
python zero.py > zero.json
g++ -std=c++17 -O3 -Wall -Wextra replay.cpp -o replay
./replay > replay.txt 2> witnesses.txt
python compare.py
```
