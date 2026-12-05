# Four Bose charts with independent generators

For the non-prime-power square parameter $m=6$, four Bose line charts realize 14 marks in the 144 sites for $H(12)=h(144)$. In the same four windows with the same four phases, allowing all subsets of all admissible marks, using a single generator class gives at most 12. Separate exhaustive Python and C++ searches prove these two finite maxima. The 14-mark ruler, in zero-based coordinates, is

`0, 9, 28, 32, 40, 46, 53, 70, 73, 75, 109, 124, 125, 135`.

Adding 1 to each mark puts it in the upstream interval $[1,144]$. Its 91 positive differences are distinct. It attains the previously known global cardinality at this parameter. The optimal lengths for orders 14 and 15 are 127 and 151, respectively. The new comparison concerns the constrained construction and leaves uniform approximate doubling open. [Published Golomb-ruler benchmark](https://dtai.cs.kuleuven.be/events/ASP-competition/Benchmarks/GolombRuler.shtml)

## Exact 14 versus 12

Take $q=13$, $V=168$, and the logarithmic Bose parent $D=\{1,3,6,7,24,60,82,97,107,123,131,142,162\}$ modulo $V$. Its generator and field construction are reproducible in `search.py`. Inside window $j$, use any desired subset of the sites $x$ satisfying $x\bmod V\in u_j D+t_j$. This includes overlaps between windows by taking the union of the available sites. Each window has at most 36 sites and is clipped to the target $[0,143]$.

| Window | Phase $t_j$ | Unit $u_j$ in the 14-mark construction |
|---|---:|---:|
| 109 to 143 | 64 | 71 |
| 28 to 63 | 76 | 145 |
| 0 to 35 | 141 | 121 |
| 40 to 75 | 72 | 97 |

The independent comparison permits all 48 invertible residues as $u_j$ at every window. For the common comparison, the four dilates $u_j D$ must be translates or reflected translates of a common set. At the specified phases each unit keeps its actual, unnormalized support, so the four raw units may differ even in the common case. The finite-field data give 12 equivalence classes of 4 units each. Maximization covers $48^4=5,308,416$ independent tuples and $12\cdot4^4=3,072$ common tuples. Window placement and phase were selected to exhibit this example. They are fixed on both sides of this comparison.

* `witness_domain.py` visits all tuples using exact unions of pairs of chart supports. It calculates an optimal Sidon subset by picking a repeated distance and branching over which one of its endpoint marks to delete. Each valid subset omits at least one such mark. The output is `witness-domain.json`.
* `verify_domain.cpp` builds the charts independently, visits all raw unit tuples, and tries to add marks in increasing order. It verifies both explicit lower witnesses. It rules out 13 marks in every common tuple and 15 in every remaining tuple. The output is `verification-domain.json`.
* With only the displayed 14 target marks available, common generators cover at most 12 even when *every phase, reflection and window placement* may vary. `cover.py` computes masks of the target marks retained by each chart. Every four-chart coverage is a union of two two-chart covers. A separate four-step subset recurrence in `verify.py` obtains the same upper bound. See `cover.json` and `verification.json`. The initial 14-mark candidates came from ordinary lifts of Bose and Singer sets and one standard optimal ruler. The search also recorded a failed attempt to cover all 14 on four fixed consecutive quarters in `fourteen.json`. [Published 14-mark seed](https://www.diva-portal.org/smash/get/diva2%3A832153/FULLTEXT01.pdf#page=44)

## Other non-prime-power parameters

At $m=10$, the parent field of order 19 gives an exact finite family of 20-mark rulers. For each unit multiplier modulo 360 and each anchor mark, place the anchor at both 0 and 360 and take all other marks in between. The family has 912 distinct normalized rulers. Each can start at any of 40 integer offsets in the target $[0,399]$. Over all 36,480 such parents and offsets, maximize the subset available in four fixed consecutive 100-site quarters, allowing all phases, reflections, and generator classes of the indicated chart field.

| Chart field | Common maximum over the family | Independent maximum over the family | Common maximum on the displayed independent witness's parent |
|---:|---:|---:|---:|
| 5 | 17 | 17 | 17 |
| 7 | 16 | 17 | 15 |
| 11 | 14 | 16 | 12 |

The same marks stay in each quarter until an offset passes a boundary. The 6,384 distinct parent-and-quarter assignments represent all 36,480 offsets. Source and full histogram are in `twenty.py` and `twenty.json`.

The wider sampled study in `pilot.json` uses 478 distinct parent rulers in ten parameter pairs, with $m=6,10,12,14,15,18$. Once a parent and four quarters are fixed, all small-field phases, reflections, and generators are optimized exactly. Independent generators retain more marks on 301 parents. For $m=18$ and chart field 17, one 36-mark parent from field 37 contains 20 marks retainable independently, versus 16 with a common generator. These are ordinary integer rulers. For each parent the result is a restriction of an already validated ruler. Their cardinalities give no improvement over the known unrestricted lower bound.

A separate experiment uses all integer sites and four consecutive quarters at $m=6$. It samples 12 phase vectors at $q=5$ and 6 at $q=7$. At fixed phase, select the specified canonical representative of each generator class and permit independent reflections. Enumerate all subsets of all 32/256 common/independent chart pools at $q=5$ and 64/4,096 at $q=7$. Ten of the 18 trials give a strict gain from 12 to 13, with every output checked independently by its integer pair sums. The raw-unit, 14-mark result above gives the stronger comparison. Files are `direct.cpp`, `direct-{5,7}.in`, and `direct-{5,7}.jsonl`.

## Reproduction

Run in this directory with Python 3 and an optimizing C++20 compiler. The programs use only standard libraries. Keep assertions enabled.

```sh
python search.py --samples 48 > pilot.replay.json
python fourteen.py > fourteen.replay.json
python cover.py > cover.replay.json
python twenty.py > twenty.replay.json
python witness_domain.py > witness-domain.replay.json
python verify.py > verification.replay.json
g++ -O3 -std=c++20 -Wall -Wextra verify_domain.cpp -o verify_domain
./verify_domain > verification-domain.replay.json
g++ -O3 -std=c++20 -Wall -Wextra direct.cpp -o direct
./direct < direct-5.in > direct-5.replay.jsonl
./direct < direct-7.in > direct-7.replay.jsonl
```

The positive examples and finite search certificates are computational. This packet contains no Lean proof of the unrestricted Erdős 30 theorem.
