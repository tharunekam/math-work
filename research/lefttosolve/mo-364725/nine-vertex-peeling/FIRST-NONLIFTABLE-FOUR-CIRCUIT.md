# The first nonliftable binary four-circuit has twenty facets

On any finite ground, every binary cycle of simplicial dimension four with at most 19 facets lifts to an integral cycle on the same support. A 20-facet binary circuit exists with no such lift. The search also classifies the only possible unsupported sign presentations among the small-apex reductions through 21. This is a combinatorial intermediate theorem for MO-364725.

Use the reduction from SMALL-FOUR-CYCLES.md. In a minimal nonliftable circuit no vertex link is the five-facet boundary of a four-simplex: its removal and replacement by the opposite facet reduces size by four and preserves liftability in the direction needed. All nonempty vertex links have at least eight tetrahedra. Consequently an N-facet minimal counterexample through N=21 uses at most floor(5N/8)≤13 vertices. On at most nine points a highest-degree apex leaves h≤floor(4N/9)≤9 off-apex five-sets. The checked nine-point enumeration 1eaaf59efcc159807b446ddd7fe3c1ad663fb7a2:nine_point_four_cycle_exceptions.cjs finds only two sign exceptions, each of weight 20, with h=5 and h=9. No circuit of weight ≤19 fails this part.

On v=10–13 points choose instead a vertex of *minimum positive* degree. Its link is a binary three-cycle with at most floor(105/v)≤10 tetrahedra. The possible link sizes are 8, 9, and 10. At 8 the link is the symmetric difference of two four-simplex boundaries sharing one tetrahedron, the six-vertex (2,4) cut. At 9 it must be a circuit, because a nonempty binary three-cycle has at least five tetrahedra. If a vertex link inside this circuit has size four, the vertex removal produces a nonempty six-tetrahedron three-cycle, impossible by the support gap. Therefore all its vertex links have at least six triangles (the smaller minimum is four and the second minimum six). It follows that there are at most six vertices. Binary three-cycles on six points are the cuts of the complete graph on those labels under tetrahedron/edge complement, so weight nine gives the (3,3) cut. A ten-tetrahedron circuit would likewise yield a forbidden seven-tetrahedron cycle on removing a vertex with four incident tetrahedra. Otherwise its minimum vertex degree is at least six, so it has at most six vertices, where possible nonzero cut sizes are 5, 8, and 9. A ten-cycle therefore consists of two disjoint-on-facets simplex boundaries. Their five-vertex supports intersect in at most three points. Size-ten links can arise in this range only at v=10. They lie on at most nine labels, hence the intersection is 1,2 or 3 points. This exhausts all minimum links without assuming local manifold topology.

Starting with each fixed link O, the checker lists off-apex five-sets H with ∂H=O in characteristic two and |H|+|O|≤21. If the discrepancy is empty early, any further continuation would leave a nonempty binary subcycle inside H; such an input is not a circuit. Otherwise choose a pending tetrahedron, try all of its unused five-set cofaces, and retain ordinary first-use ordering of previously unknown labels, with the fresh choice last. The search skips a branch when there are too many pairwise incompatible pending tetrahedra for the remaining facet budget. Two such requests conflict only when their union has more than five labels. The binary kernel and integral sign tests at a terminal are exactly those in SMALL-FOUR-CYCLES.md. Source a9267a76c65ffc2e8016113723d48e0f1518a9a7:four_cycle_all_grounds.cjs takes kind, weight cap, visit bound, first-choice index (−1 for all), and the number of nonapex ground labels. Kind 8 or 9 means the indicated six-point cut; kinds 11–13 indicate overlap 1–3 for weight ten. Every required run had zero cutoff and zero failed lift.

```
10 8 5558 130 113 113 0
10 9 2601 79 78 78 0
10 11 6216 151 0 0 0
10 12 6398 151 0 0 0
10 13 3287 93 16 16 0
11 8 6879 130 113 113 0
11 9 2987 79 78 78 0
12 8 7131 130 113 113 0
13 8 7145 130 113 113 0
```

The columns above are total ground size, minimum-link type, visits, terminal presentations, binary circuits, integral sign lifts, and unresolved cases. The complete nine-point slice is:

```
off_apex 1 connected_types 1 weight_through_21 1 circuits 1 integrally_lifted 1
off_apex 2 connected_types 1 weight_through_21 1 circuits 1 integrally_lifted 1
off_apex 3 connected_types 3 weight_through_21 3 circuits 2 integrally_lifted 2
off_apex 4 connected_types 10 weight_through_21 10 circuits 7 integrally_lifted 7
UNRESOLVED 5 15 220,218,213,203,199
off_apex 5 connected_types 37 weight_through_21 16 circuits 15 integrally_lifted 14
off_apex 6 connected_types 219 weight_through_21 16 circuits 15 integrally_lifted 15
off_apex 7 connected_types 1482 weight_through_21 18 circuits 9 integrally_lifted 9
off_apex 8 connected_types 10880 weight_through_21 18 circuits 12 integrally_lifted 12
UNRESOLVED 9 11 124,94,91,87,79,61,59,55,47
off_apex 9 connected_types 74255 weight_through_21 19 circuits 11 integrally_lifted 10
unresolved 2
```

For sharpness take nine ground labels, apex 8, and the five off-apex five-sets with bitmasks 220, 218, 213, 203, 199. Add the apex over the fifteen tetrahedra of odd degree in their boundary. Thus the full circuit has 20 specified facets. The signed matrix on its even tetrahedra has rank 4 over F₂ and rank 5 over F₃, as checked directly by the code below. The former rank (with all-ones null-vector) gives an actual circuit after coning. The latter implies full rational column rank, which precludes any nonzero integral lift. The other sign exception gave even-row rank nine over F₃ as well. No identification between the two displayed presentations is needed.

```python
H=[220,218,213,203,199]
rows={}
for j,t in enumerate(H):
    for i in range(8):
        if t >> i & 1:
            r=t^(1<<i)
            rows.setdefault(r,[0]*len(H))[j]=(-1)**((r&((1<<i)-1)).bit_count())
def rank(p):
    pivots={}
    for a in rows.values():
        if sum(x!=0 for x in a)%2: continue
        v=[x%p for x in a]
        for j in range(len(H)):
            if not v[j]: continue
            if j not in pivots:
                pivots[j]=[x*pow(v[j],-1,p)%p for x in v]
                break
            coeff=v[j]; v=[(x-coeff*y)%p for x,y in zip(v,pivots[j])]
    return len(pivots)
assert (rank(2),rank(3))==(4,5)
```
