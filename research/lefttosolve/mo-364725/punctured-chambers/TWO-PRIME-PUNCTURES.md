# Punctured 3/5 torsion chambers and their possible interfaces

All physical puncture gluings of the cyclic four-dimensional index-three carrier at 5ed264ae60b0e0048432bea0f5515baea8a09221 and the following degree-five carrier have a full 131-column unit minor. Independently, the Mayer–Vietoris obstruction below explains why a single simplex-boundary interface cannot realize an acyclic counterexample, in any dimension.

## The concrete physical family

For the degree-five Moore disk use a three-vertex base circle b₀,b₁,b₂, a 15-vertex rim rᵢ and tip c. The top triangles for each i are (bᵢ,bᵢ₊₁,rᵢ₊₁), (bᵢ,rᵢ,rᵢ₊₁), (rᵢ,rᵢ₊₁,c), with cyclic indices on their respective circles. This is the mapping cylinder of a fivefold degree map followed by the coned rim. Perform two one-point suspensions at the tip and then a split copy of the tip. Equivalently, each old cone triangle now uses all three split tips with its rim edge. Each of the other 30 triangles uses each two-element subset of the split tips. The result has 105 distinct five-facets on 21 vertices. The translations of the rim and permutations of the three split tips have three top-face orbits. On the index-three side the cycle translations have four orbits, each of size seven.

Delete one top simplex on each side and identify their five-vertex boundaries by a bijection. The remaining 27+104=131 physical top columns are all distinct. The four times three puncture representatives and 120 interface bijections cover all gluings; residual equivalent slots can occur. For each of all 1,440 slots, puncture_unit_rows.py selected a literal signed forest of double ridge rows and one or two singular ridge rows. An independent generic integer determinant program reconstructed all these physical row sets, used signed integer Schur complements on the complete 131-column matrices, and found absolute determinant one in all 1,440 cases. It does not assume a reduced sheet model or reuse the cut-count determinant. The archived receipt therefore rules out this complete family as possible examples with no physical unit.

The immutable code and witness archive are at 4460df35c55b9a04e26a7472e3c0b0a91cbbdf94 in this directory. Run

```sh
python3 puncture_unit_rows.py
python3 verify_puncture_determinants.py
sha256sum puncture-unit-rows.json
```

The compact receipt is 52,791 bytes decoded. Its SHA-256 is b2fe98ec11cc6d3a4646bb77e3512f6a4140f830700d92f89c5556f90654f016. All successes use one of the first twelve deterministic row-order seeds. The degree-three and degree-five defects alone do not preclude a physical unit.

## A necessary interface in every dimension

Let B be a finite D-complex, D≥2, let t be a single top simplex, and let U be B with just t removed. Suppose U is part of an integral-acyclic complex X=U∪Y, where the interface I=U∩Y has dimension at most D−1 and contains all of ∂t. Mayer–Vietoris surjects H_(D−1)(I;F) onto H_(D−1)(U;F) over every field F. The pair (B,U) then surjects onto H_(D−1)(B;F). The literal chain ∂t is a nonzero cycle of I mapping to zero in B. Consequently

    dim Z_(D−1)(I;F) ≥ 1 + dim H_(D−1)(B;F).

In particular if B has nonzero (D−1)-homology over a field, an interface consisting of ∂t alone is impossible. This also follows directly over the integers: H_(D−1)(U)/〈[∂t]〉 is H_(D−1)(B), and a single interface sphere cannot cover that quotient in an acyclic union.

When I supports a cycle not proportional to ∂t it must contain at least 2D+1 actual D-element ridges. In addition to the D+1 in ∂t, take a supported exterior D-set with a vertex w outside t. At least D−1 of its codimension-one subfaces contain w, each requiring a different further exterior D-set in that cycle. At equality there are exactly D exterior D-sets. Each has exactly one vertex outside t, their common w, and their (D−1)-set bases in t form the boundary of a (D−1)-simplex r⊂t. Thus the entire interface at this first possible size is ∂t∪∂(r∪{w}). To see the final boundary assertion directly, pick one base; its D−1 subfaces require all D−1 other bases, and their remaining pairwise incidences force the same added vertex (for D=2, the two one-point bases directly form the two endpoints). These two oriented simplex boundaries span all its cycles. In particular at equality H_(D−1)(B;ℤ) is cyclic. More interior attachments are necessary whenever this quotient needs two independent generators.

For the actual cyclic core B in the first paragraph, use its full two-skeleton on eight vertices and its 63 occupied tetrahedra. The signed third boundary has rank 35; the binary greedy independent rows/columns in increasing mask order yield a 35-square minor −1, readily checked with classify_cores.py. Its fourth boundary has rank 28 and saturation index exactly three. Thus H₃(B)=ℤ/3. Puncturing at any top destroys its full-support ternary relation and leaves H₃(U)=ℤ, with [∂t] equal to three times a generator up to sign. For the punctured fivefold Moore carrier the corresponding numbers are ℤ and five. The punctured union along their simplex boundaries therefore has H₃=ℤ by Mayer–Vietoris. It does not itself satisfy the original integral acyclicity hypothesis.
