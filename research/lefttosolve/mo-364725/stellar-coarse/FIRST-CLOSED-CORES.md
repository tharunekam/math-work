# The sharp first closed tetrahedral size and its physical minors

Let F be a finite family of distinct abstract tetrahedra. Take columns to be their oriented boundaries in the rows of all actual triangular faces. Call F closed if every occupied triangle has at least two incident tetrahedra. A closed family is nonempty here.

**Finite classification.** With independent columns over F₂, the least possible size of a closed family is exactly 23. Up to vertex relabeling there are six such families of size 23, each on eight vertices. Four have top boundary rank 22 over F₃. The other two have actual 23-by-23 signed minors of determinants −1 and +1. Thus every injective integral tetrahedral boundary with primitive image and at most 23 columns has an actual full-column unit minor. Through 22 tetrahedra a triangular unit minor always exists already under binary independence. The vertex set is unrestricted.

The six certificates in `cores23.jsonl` encode a simplex by the sum of its vertex powers of two. Each negative record contains a nonzero mod-3 nullvector indexed by its literal tetrahedra. Each positive record lists the selected physical triangles in determinant order. Signed incidences use increasing vertex order. Independent Smith normal forms of all three simplicial boundaries give integral acyclicity for both positive examples. Each of the four negative examples has reduced homology ℤ/3 in degree two only. The three-dimensional face vectors are (8,27,43,23) in five cases and (8,28,44,23) in the last mod-3 case.

## Reduction to a finite list of rooted links

In a closed family, each vertex link is a triangle family whose occupied edges have degree at least two. The link of any of its vertices is a nonempty simple graph of minimum degree two, hence has at least three vertices. Thus the triangle link has graph minimum degree three. If it has d triangles, its edge count is at most floor(3d/2) and its vertex count is at most d.

A link of size four must be the four faces of a tetrahedron, since it has at most four vertices. A link on fewer than four triangles is impossible. Five triangles need at least five vertices, hence at least eight graph edges, which exceeds floor(15/2). If a vertex v has degree four, replace its four incident tetrahedra by the tetrahedron on its four neighbors. The latter is absent, since otherwise these five columns sum to zero mod 2. Each old boundary triangle opposite v retains its degree, and all triangles through v disappear. Replacing the new boundary column by the sum of the four removed ones lifts any putative binary dependence to the original family. This produces a closed independent family three tetrahedra smaller.

It suffices first to rule out all closed binary-independent families through 22 by a least-size contradiction. Such a minimum has vertex degree at least six. The independent seven-vertex enumeration in `SMALL-CORES.md` allows us to assume at least eight vertices. For a least-degree vertex with degree d and a cap L ≤ 23, the number of occupied vertices is at most floor(4L/d) and d ≤ floor(4L/8) ≤ 11. At L=23, once smaller sizes have been ruled out, the same argument covers every 23-facet closed family.

The Python link generator begins with one triangle. While a degree-one edge exists, attach a triangle along a deterministic such edge, using an existing vertex or the next fresh label. A target completion must at some stage supply a second coface of that edge; it may supply it immediately. When the partial family is closed, permit every next triangle on old vertices or on any mix of old and consecutively labeled new vertices. This permits disconnected strata and early closed subfamilies. Discard partial results exceeding the budget, and identify isomorphic partials by exact vertex-color refinement with exhaustive individualization. Skipped twins have their literal transposition checked as an automorphism. The numbers of link types of sizes 4 to 11 are 1, 0, 1, 1, 6, 3, 21, 25.

For each feasible rooted link, install the entire star and forbid any further tetrahedron at its apex. The C++ search chooses an occupied degree-one triangle with the fewest possible cofaces. It branches on the first chosen coface, forbidding the already traversed siblings. The sole fresh-label option follows all existing-label options. The cap on vertices is floor(4L/d). Binary elimination rejects dependent additions. Each occupied edge has degree at least three by its circle-or-more link, and each occupied vertex has degree at least d. A remaining tetrahedron can reduce the current deficits by at most six edge incidences and four vertex incidences. Each remaining tetrahedron covers at most one current open triangle plus its explicitly enumerated excess coverage. Stopping at any closed partial suffices because the first obstruction to peelability is inclusion-minimal. At this first size no proper nonempty closed subfamily exists.

## Reproduction

Run in this directory with unmodified Python 3 and a C++20 compiler.

```sh
python minimum_star_links.py 11 links.json
python - <<'PY' > links.txt
import json
for link in sorted(json.load(open("links.json")), key=len):
    if len(link) >= 6:
        print(len(link), *link)
PY
g++ -O3 -std=c++20 minimum_star.cpp -o minimum_star
./minimum_star 23 < links.txt > rooted.log 2> presentations.txt
python classify_cores.py presentations.txt > certificates.jsonl
cmp certificates.jsonl cores23.jsonl
```

The release implementation visited 86,315,662 partial families, pruned 1,754,012 binary dependencies and returned 33 terminal presentations in 53 permissible link cases. All 33 have 23 tetrahedra. The rooted log SHA-256 is `2a11e8e32b0076c60474c5ee8cebdf495c2c1d1118de077ba399dae4091416bd`. A distinct labeling/implementation traversed 86,559,807 partials and returned the same six isomorphism classes with the same multiplicities. Labels are independently canonicalized by all 40,320 permutations of eight vertices before the final finite-field or integer check.

If a triangular row has degree one, remove it and its unique column. Any physical full unit of the residual family extends by Laplace expansion. At ≤23, iterating gives an empty family or one of the six first cores. Primitivity together with injectivity gives independence over every prime, so the four mod-3-dependent cases cannot occur. This proves the claimed unit bound.

A separate positive control, `dunce_one_point_suspension.py`, produces a 26-tetrahedron nonpeelable contractible example with 46 degree-two and four degree-three triangular rows and verifies an actual determinant −1. Its underlying eight-vertex Dunce hat is the 17-triangle facet list displayed in the published triangulation catalogue ([digitized source](https://d-nb.info/991281829/34)). The finite classifications concern original simplicial triangulations. A complete proof or counterexample to MO-364725 remains open.
