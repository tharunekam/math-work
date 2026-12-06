# Five nonfork holes are impossible in the 334-edge, 91-arc residual

Suppose a sixteen-colour template has 334 ordinary triples, 91 directed pairs, and precisely five missing ordinary triples which do not contain a fork. Call the latter triples holes. We use the ordinary seventeen-vertex upper bound 405 and the previously proved fourteen- and fifteen-colour deletion inequalities in the two adjoining notes `../17-clone-cuts.md` and `../residual-91-holes.md`. This finite obstruction concerns one case of the template problem.

## Variables and local filters

There are 29 blank pairs. At vertex i let b be its blank degree, hᵢ its number of holes, and 6+u its outdegree. The previous identities give

    Σb = 58,    Σu = −5,    Σu² = 17,    Σq = 16,
    q ≥ 0,    b + 2q ≥ 4,    q ≤ 7−b−u,
    Σ(j→i)uⱼ = 4b−13−hᵢ−u(u+1)/2−q.

Every vertex misses at least two holes, so hᵢ ≤ 3. The previous single-clone bound gives b ≤ 6. For the lower bound, Cauchy–Schwarz and parity yield Σ|u| ≤ 15 and the total negative mass is at most 10. If b ≤ 1 then q ≥ 2. The displayed incoming-weight identity would imply 4b ≥ 13+2−10 = 5. Thus 2 ≤ b ≤ 6. There are thirteen possible sorted vectors of sixteen deviations u. For fixed (b,hᵢ,u), the incoming degree is 9−b−u. The sum over this many other deviations is bounded by the sums of the smallest and largest such subsets. These bounds, the single-clone upper bound on q, and the two lower bounds on q give the finite list of local options.

## A triangle forced by a tight cover

If a set C meets every hole, then every four-set in its complement contains a fork. The blank graph of this complement has at most as many edges as vertices, and any cycle in it must be a triangle. The underlying characterization, including the exclusion of cycles of every length at least four, is proved in `../../uniform-fourteen/blank-cycle-cover/THEOREM.md` (blob `e691743d5fc478dae0d5f760b14ffaa323934fb3`).

The number of blank edges outside C is 29−Σᵢ∈C bᵢ+e(C), where e(C) counts blank edges inside C. Hence Σᵢ∈C(bᵢ−1) ≥ 13+e(C). Every minimal cover has at most five vertices, since each vertex of a minimal cover meets a hole missed by the other cover vertices. If its cost Σ(b−1) equals 13 then e(C)=0 and the complement has precisely as many edges as vertices. It contains a cycle, necessarily a blank triangle T. This T contains no hole.

For an outsider v, let r(v) be the number of its arcs into T. If there is no hole consisting of v and two vertices of T, then the four-set T∪{v} must contain a fork. Only v can be its source because all three pairs in T are blank. Thus r(v) ∈ {2,3}. An outsider where a hole does occur may have any r(v) ∈ {0,1,2,3}. Let m count the distinct outsiders where this occurs. Both checkers further relax the condition by allowing *any* m outsiders to take the exceptional roles.

No arcs are internal to T. Summing incoming degrees and incoming weights over its three vertices gives

    Σ(v∉T) r(v)     = 27 − Σ(i∈T)(bᵢ+uᵢ),
    Σ(v∉T) uᵥ r(v)  = Σ(i∈T)(4bᵢ−13−hᵢ−uᵢ(uᵢ+1)/2−qᵢ).

For a fixed deviation histogram and fixed choices at the three vertices, the C++ check bounds the second left side at the required value of the first. For its minimum, one can assign the exemptions to the largest deviations. Indeed if an exempt outsider has smaller deviation than a regular outsider, exchange their roles; when the exempt outsider sent fewer than two arcs, exchange the two arc counts as well. This preserves feasibility and weakly decreases the weight. Among the resulting assignments, start all regular outsiders at two, all exempt outsiders at zero and fill the lowest deviations first to the prescribed total, up to three each. Reversing the order gives the maximum. These extrema must overlap the right-hand interval as q ranges over the three vertex options.

## Exhaustion and replay

The Python generator adds each new hole to three vertices chosen by their previous incidence types, including unoccupied vertices, and rejects repeated holes. Renaming the holes and sorting vertex incidence masks gives a canonical key for the unlabeled hypergraph. The numbers of classes through five holes are 1, 3, 12, 66, 445. The maximum support of fifteen guarantees all can be embedded on sixteen vertices.

The C++ checker generates 2 ≤ b ≤ 6 with sum 58 and sorts degrees only within identical vertex incidence types. It enforces each minimal-cover cost and the lower bound for Σq using minimum local q over all compatible deviation histograms. Twenty-five of the 445 shapes pass, with 4,826 assignments in total. Each emitted assignment lists its sixteen incidence masks followed by its sixteen degrees. For each histogram compatible at every vertex, each tight minimal cover needs at least one allowed triangle in its complement. Exhausting the choices leaves **zero** assignments.

The independent Python replay reconstructs minimal covers by Cartesian products of choices from the five holes, computes attainable pointwise incoming weights by subset enumeration, and checks both triangle sums by integer dynamic programming. For each outsider it tries all four choices of r, retaining states indexed by total r and the number sending fewer than two arcs; bits encode the possible total signed weights. The replay independently excludes each emitted assignment. Its logic uses neither the sorted-weight extremum argument nor the C++ list of permitted triangles.

Run in this directory with Python 3 and a C++20 compiler:

```sh
python five_shapes.py > five-shapes.txt
g++ -O3 -std=c++20 -Wall -Wextra -pedantic five_search.cpp -o five-search
./five-search < five-shapes.txt > five-assignments.txt
python five_replay.py < five-assignments.txt
```

The verification receipt records the command outputs and hashes. Together with the previous exclusions this gives 6 ≤ h ≤ 11 for the 334-edge, 91-arc residual under the stated ordinary bounds. The enumeration and its replay are exact finite computations outside Lean.
