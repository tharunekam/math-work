# A finite loss for every relative phase and common cut

Fix the relative trace-one Bose pool $D$ of size $q$ over the binary field and put $E=5D$, $V=q^2-1$. For every relative shift $a$ and every common shift $b$, consider integer Sidon rulers on $[0,4V-1]$ supported on the residues $(D+b)\cup(E+a+b)$. Even when residue labels may occur in several windows, these rulers fall short of $2q$ at each of the following three field orders.

| $q$ | Relative phases | Common cuts per phase | Minimum number of typed labels forced missing | Physical marks, at most |
|---:|---:|---:|---:|---:|
| 128 | 16,383 | 16,383 | 4 | 255 |
| 512 | 262,143 | 262,143 | 8 | 1,019 |
| 2,048 | 4,194,303 | 4,194,303 | 8 | 4,091 |

These are certified lower bounds on omissions and upper bounds on physical cardinality. The computations do not determine the optimum. The interval length here is four full periods. The results are finite and do not bound the extra strip in the larger square $4(q+2)^2$.

## Why a short difference can force an omission

Labels are typed by their originating pool. Assign each retained physical site to one available type and choose one representative for each retained typed label. Distinct retained labels now have distinct physical marks. Put $C(t)=|D\cap(E+t)|$. For $0<r<V/2$ outside the subgroup of multiples of $q+1$, when $C(a+r)=C(a-r)=3$, exactly eight directed pairs of original typed labels have difference $r$ modulo $V$. There is one internal pair in each pool and three in each cross-pool orientation.

Write $y$ for the unshifted base representative of the tail of each of the eight pairs, taking the relative shift $a$ into account. At common cut $b$, the pair wraps precisely if $(y+b)\bmod V\ge V-r$. These cuts form $r$ consecutive residues starting at $-y-r$. Let $U_r$ be the union of the eight wrap intervals. If $b\notin U_r$, all eight ordinary base differences point forward by $r$. Their physical differences can only be $r+jV$ with $-3\le j\le3$, giving at most seven values. Distinct directed pairs of retained labels cannot have equal signed differences in an integer Sidon ruler. At least one label incident to the eight pairs must therefore be omitted.

Every physical mark beyond the first retained occurrence of a label yields a distinct positive distance divisible by $V$. Only $V,2V,3V$ fit in four periods, so there are at most three extra physical marks. No window order or assignment is needed.

## The three finite certificates

* **At $q=128$**, for each relative phase choose the first 64 qualifying $r$ up to 4,095, or all if fewer occur. The largest used was 3,861. Changes in the sets $U_r$ split all 268,402,689 ordered phase/cut pairs into 3,842,016 segments on which the collection of forced rows is constant. Each row requires deletion of one of its incident labels. To test a deletion budget, choose a forced row, try all its incident labels, and recurse on rows left uncovered. This exhausts every candidate solution within the budget. No deletion set of size at most three covers all forced rows on any segment. See `transversal.cpp` and `q128-cover4.json`.
* **At $q=512$**, the first 64 qualifying rows up to 6,000 exist at every phase. An exact union-of-intervals sweep computes the minimum over cuts of the forced-row count. A second sweep over the raw eight intervals independently tracks how many distinct rows wrap. For each label count its incident chosen rows and add the largest such scores until reaching that minimum. This certifies at least eight deletions at every relative phase except 90,423, where this particular computation certifies seven. At this phase an independent program checks all 262,143 cuts individually. The first 96 qualifying rows have at least 65 simultaneously forced rows and require at least 11 deletions. The first 192 strengthen this to 17. See `q512-sweep64.json`, `q512-single.json`, `sweep.cpp`, and `single.py`.
* **At $q=2048$**, find eight groups of qualifying rows with empty intersections of their wrap unions. Every common cut therefore needs a missing label in every group. The sets of incident typed labels of the eight groups are disjoint, so eight different missing labels are required. The greedy search reaches eight groups at every one of the 4,194,303 relative phases, using no $r$ larger than 2,965. Each group uses at most five rows. The program independently checks emptiness by testing zero and every left endpoint of each raw wrap interval. These include the start of every nonempty component of a simultaneous wrap set. In total, 33,554,424 groups and 68,514,028 rows were checked. See `all.cpp` and `q2048-eight.json`.

The common C++ model uses $X$ in the binary fields given by polynomials 0x402b, 0x40027, and 0x400003, respectively. It checks that $X$ has period $V$ and constructs $D$ from the relative trace. The table verifier exhausts all original modular pair differences, comparing the directed pair entries with the displayed residues and checking completeness. The supplementary Python computation reconstructs the exceptional phase directly from its typed residues. Earlier, weaker runs are included for comparison.

## Reproduction

Compile with assertions enabled. Python uses NumPy.

```sh
g++ -O3 -std=c++20 -Wall -Wextra check_tables.cpp -o check_tables
./check_tables
g++ -O3 -std=c++20 -Wall -Wextra all.cpp -o all
./all 2048 8 4096
g++ -O3 -std=c++20 -Wall -Wextra transversal.cpp -o transversal
./transversal 128 64 4095 4
g++ -O3 -std=c++20 -Wall -Wextra sweep.cpp -o sweep
./sweep 512 64 6000 1
python single.py
```
