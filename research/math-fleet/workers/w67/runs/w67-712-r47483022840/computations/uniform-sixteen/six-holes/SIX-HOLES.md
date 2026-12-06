# Exclusion of six nonfork holes at 334 ordinary triples and 91 arcs

Assume six missing nonfork triples on sixteen vertices. As in the adjoining five-hole obstruction, this case uses the fourteen- and fifteen-colour deletion bounds and the ordinary seventeen-vertex upper bound 405. Work throughout with the original directed template and its simple graph of blank pairs. The deviations satisfy Σu = −5, Σu² = 15, and the six hole incidences per vertex are bounded by hᵢ ≤ 4. The same estimates give 2 ≤ bᵢ ≤ 6, Σbᵢ = 58, and Σqᵢ = 16. In particular Σ|u| ≤ 15 and the negative mass is at most 10, so bᵢ ≤ 1 is excluded by the same degree identity as in `../five-holes/FIVE-HOLES.md`.

Adding a sixth distinct triple to every five-hole incidence system on sixteen points and sorting the incidence masks after all 720 permutations of the hole names gives 4,277 six-hole classes. With the updated square budget there are nine deviation histograms. The pointwise incoming-weight bounds, total q cost and cover inequalities from the five-hole checker leave 261,903 blank-degree assignments spread over 759 shapes. For each possible histogram each tight cover still needs a blank triangle in its complement. The two sums over incoming arcs to a putative triangle, with arbitrary arcs allowed at every exempt outsider, reduce the list to 2,049 assignments on 30 shapes.

## A direct edge bound for designated triples

Let G be a simple graph on n ≥ 1 vertices, let F be t designated vertex triples, and suppose every induced vertex set avoiding all of F is a forest. Then e(G) ≤ n−1+t. Prove this by induction on n. The ordinary forest bound handles t=0, including n=1,2. When t>0, one has n≥3. After deleting a vertex v, exactly t−tᵥ designated triples remain, where tᵥ counts those containing v. The induction hypothesis bounds the edge count after deletion by n−2+t−tᵥ. Summing over v gives

    (n−2)e(G) ≤ n(n−2)+(n−3)t.

Thus e(G) ≤ n+t−t/(n−2) < n+t. Integrality gives the stated bound.

Apply this lemma with F consisting of the six holes and all other potential blank triangles. An induced set avoiding F has the fork-cover property, so its blank graph cannot contain a cycle of length at least four, by the characterization in `../../uniform-fourteen/blank-cycle-cover/THEOREM.md`. Its triangles were explicitly excluded as well. The 29 blank edges therefore require |F| ≥ 14 on sixteen vertices. Of the 2,049 survivors, 2,017 have |F|=6, eighteen have |F|=8, twelve have |F|=9, and two have |F|=12. This independently excludes every survivor.

## Contracting the vertices outside the obstructions

For each residual assignment, form a family F of triples. Include every hole and every other triple which could be a blank triangle in at least one histogram passing the pointwise bounds at all vertices. The candidate test relaxes the identities as in the five-hole obstruction. Adding extra triples to F is harmless.

On a vertex set avoiding all triples of F, the blank graph is a forest. Indeed it avoids every nonfork hole, so the fork-covering characterization from `../../uniform-fourteen/blank-cycle-cover/THEOREM.md` excludes every cycle of length at least four. Any remaining cycle would be a blank triangle, also included in F.

Let K be the union of F and write k = |K|. Every original blank component meets K. Otherwise it is a forest, while every one of its vertices has global blank degree at least two. In every connected component choose a spanning forest rooted at all its K-vertices, with exactly one root per tree. For example, attach every nonroot to a neighbour one step closer to K. This gives 16−k forest edges. Contract those edges. The resulting graph has k vertices and exactly 29−(16−k) = k+13 edges, counted with multiplicity before proving simplicity.

If a contracted edge were a loop, its original edge and the tree path between its ends would form a cycle supported on at most one root. Two parallel edges between distinct roots likewise give a cycle in the union of their original edges and the two root trees. Neither union contains a triple of F, which contradicts the forest property. This proves simplicity. More generally, a cycle whose roots avoid F would lift to a cycle in the original union of those roots' trees, using the unique tree paths between its consecutive edge endpoints. This union contains just the chosen roots from K, so it too avoids F. Hence every induced subgraph on a nonempty root set S avoiding F has at most |S|−1 edges.

## Exact upper bounds on the contracted graph

The 2,049 rows give 39 distinct families F, with 10 through 16 supported vertices. For each F the certificate contains nonnegative rational weights on sets S avoiding F. Multiply their bounds e(S) ≤ |S|−1 by these weights. For each pair whose total coefficient is below one, add the missing multiple of the upper bound one on a simple pair. The sum bounds the total number of edges and is strictly below k+13 for each family. For example, the bound 376/13 is below the required 29 for one of the sixteen-point families.

The independent verifier reads the rational weights using exact fractions, checks all their supporting sets, recomputes each bound, and verifies it covers the matching rows. It also independently replays the possible-triangle calculation using subset enumeration and integer dynamic programming from the five-hole package. It confirms that F includes every triangle allowed by its exact relaxation. The finite obstruction therefore excludes six holes. With the previous cases it gives **7 ≤ h ≤ 11** for this residual under the stated ordinary bounds.

Replay from this directory:

```sh
python ../five-holes/five_shapes.py > five-shapes.txt
g++ -O3 -std=c++20 -Wall -Wextra -pedantic six_shapes.cpp -o six-shapes
./six-shapes < five-shapes.txt > six-shapes.txt
g++ -O3 -std=c++20 -Wall -Wextra -pedantic six_scan.cpp -o six-scan
./six-scan < six-shapes.txt > six-residuals.txt
PYTHONPATH=../five-holes python six_replay.py six-certificates.json < six-residuals.txt
```

Each residual output row holds its sixteen incidence masks, sixteen blank degrees, and the vertex masks of F. In the certificate the sets S are masks in increasing order of supported original vertex indices. The generation and verification use exact finite combinatorics outside Lean. Verification requires only a C++20 compiler, Python's standard library, and the five-hole sources.
