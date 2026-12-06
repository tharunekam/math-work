# Eight nonfork holes are impossible at 334 triples and 91 arcs

Work on sixteen colours under the ordinary bounds used in the adjoining residual notes. For h=8, the deviation equations are Σu=−5 and Σu²=11. They yield five sorted histograms. Each vertex has hᵢ≤6, blank degree 2≤bᵢ≤6, and Σbᵢ=58. The proofs of the incoming-weight test and the finite characterization of blank graphs on sets avoiding holes are in the five-hole package. The forest edge lemma and its contraction argument are in the six-hole package; the deletion counts are in the seven-hole package.

Extend every seven-hole shape by every incidence-type choice of a distinct eighth triple. Canonicalize by stable intersection-colour refinement and permute within the resulting colour classes, as in the seven-hole generator. This yields 844,165 eight-hole isomorphism classes on sixteen vertices.

For a provisional family F include the eight holes and every potential blank triangle. Allow arbitrary compatible deviations and all blank-degree choices at its three vertices in this first pass. Every nonempty vertex set avoiding F induces a blank forest, so the fourteen-unit deletion inequality from the seven-hole argument applies. Of all the shapes, 735,602 meet the incidence and cover bounds, 580,816 have at least fourteen members in F, 46,074 pass singleton deletion, and 6,025 pass pair deletion. Enumerating the blank degrees with these deletion bounds, the original cover costs, and the local lower bounds on the sixteen q units leaves 3,162 assignments on just 23 shapes.

The Python checker independently verifies the complete list of 144 rejected provisional triangle signatures using exact subset enumeration and the outsider-weight dynamic program. It then rechecks all five histograms for each of the 3,162 emitted assignments at the actual blank degrees. A histogram is either impossible at an individual vertex, or yields an exact family F for the relaxed triangle-weight constraints. Among the 15,810 histogram/assignment pairs, 6,778 fail the local options. A further 8,984 have fewer than fourteen possible triples, 32 violate a singleton deletion bound, and 14 violate a pair deletion bound.

The two remaining histogram/assignment pairs both have F consisting of all triples of a seven-set A and the triple on a disjoint three-set B. Each vertex of B has blank degree five. Contract the six unsupported vertices onto the ten roots as in the six-hole note. An original root v keeps blank degree at least bᵥ after contraction: if its branch contains the nonroots W, the contracted degree is bᵥ+Σ(w∈W)(b_w−2). Simplicity of the contraction and the rooted tree property justify subtracting two degrees per contracted tree edge. Thus the resulting simple graph has 23 edges and its three B-degrees sum to at least fifteen.

Let a count its edges internal to A, b those internal to B, and x its cross edges. Each choice of two roots from A and two from B avoids F, so its four-set contains at most three edges. Summing over all 21·3 choices gives

    3a+21b+12x ≤ 189.

Yet a+b+x=23 and x+2b≥15 give 3a+21b+12x=69+9(x+2b)≥204. This contradiction excludes the last two cases. The Python verification also checks the partition inequality by exhaustive integer counts. In total this excludes h=8, leaving **9 ≤ h ≤ 11** in the 334-edge, 91-arc residual under the stated bounds.

Replay from this directory after generating the seven-shape input:

```sh
g++ -pipe -O2 -std=c++20 -Wall -Wextra -pedantic eight_shapes.cpp -o eight-shapes
./eight-shapes < ../seven-holes/seven-shapes.txt > eight-shapes.txt
g++ -pipe -O3 -std=c++20 -Wall -Wextra -pedantic eight_scan.cpp -o eight-scan
./eight-scan < eight-shapes.txt > eight-audit.txt
PYTHONPATH=../five-holes python eight_replay.py < eight-audit.txt
```

Inputs and generated outputs are identified by SHA-256 in the receipt. The finite computations use C++20 and Python's standard library outside Lean.
