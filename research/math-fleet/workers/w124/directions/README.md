# Reconstructing the three published direction designs

For each of Vedran Krčadinac’s three Steiner 2-(66,6,1) designs, erase any three, four or five labels from the blocks, keeping their unlabelled positions and the incidences of all other points. Every completion gives back the initial design up to permuting the erased labels. This is a finite calculation about these three designs. It leaves open the construction of a different design and the 133-point space in MO460505.

For each erased set, an affected block is one with at least one missing label. Its footprint consists of its unerased points. The thirteen affected blocks incident with a reconstructed point must partition all unerased points by their footprints. The search picks an uncovered point of minimum available degree and tries every incident footprint disjoint from previous choices. When all points are covered, it enumerates all ways to fill the remaining places with empty footprints. This gives exactly the candidate pencils of thirteen blocks. Each old pencil must be recovered, which is checked separately for every erasure.

The second search selects an unordered collection of as many pencils as there are erased labels. Every two pencils must have exactly one common block. Every affected block must recover its original size. These conditions are necessary and sufficient to restore all pair incidences, and taking the pencils in order of their binary masks removes arbitrary permutations of the erased labels. The code verifies every original pair incidence and verifies the common order-thirteen permutation against the actual input blocks before reducing erasures by symmetry. Orbit sizes sum to the binomial coefficient in each run.

| Erased labels | Labelled sets per design | Extra pencils for designs 1, 2, 3, counted on orbit representatives | Completions using a new pencil |
| --- | ---: | --- | ---: |
| 3 | 45,760 | 0, 0, 0 | 0 |
| 4 | 720,720 | 2, 0, 0 | 0 |
| 5 | 8,936,928 | 124, 0, 0 | 0 |

The input is the author's [published classification data](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des). The parser verifies the original SHA-256 digest and all pair incidences. The decoded table has SHA-256 b2c8bcac6cef94ba54512f70d97df37ecea0f6b63429c5afec013616a24ddeb9. The through-five.json receipt contains one row per size per design. These C++ results are research computations and carry no Lean kernel receipt.

Reproduce from this directory in an empty output directory using GCC 14.2 or compatible, keeping assertions enabled.

```sh
python3 prepare.py --out tables.txt
g++ -std=c++20 -O3 -Wall -Wextra pencils.cpp -o pencils
python3 run.py --tables tables.txt --sizes 3 4 5 --out results
```
