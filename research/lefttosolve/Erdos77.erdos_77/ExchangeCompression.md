# Block caps and strict exchange compression of full Ramsey witnesses

Written finite mathematics extending (97)-(99) of ConditionedSelection.md; no parent solution.

## 1. Block probability bound (100)

For a fixed blue rectangle B, retain the notation G, G_p and f_p of (97). Partition B into arbitrary nonempty blocks C. Each product of f_p over a block is nonnegative increasing on outside bits. Repeated Harris, now on blocks rather than individual variables, gives

    P(B subset H | F) <= product_C [ Q_C / E product_{p in C} f_p ],
    Q_C = product_{p in C} q_p.

In particular, on the event all G_p for p in C hold the product equals 1; on its complement the product is at least Q_C. Therefore

    P(B subset H | F) <= product_C
       Q_C / [Q_C + (1-Q_C) P(intersection_{p in C} G_p)].       (100)

For each block one may use the maximum of this denominator lower bound and the product of individual E f_p (or recursively any finer partition). In the common-competitor example R={{p,x},{q,x}}, B={p,q}, the one-block estimate is exact and the singleton cap is strictly weaker for 0<s<1. This exploits common outside competitors without read-load inflation. Given a set T outside B hitting every incident red competitor set A minus B for p in C, the intersection event has probability >= product_{v in T} q_v. For uniform rate s this makes the corresponding block factor <= s^|C|/[s^|C|+(1-s^|C|)s^|T|]. If |T|<|C|, it tends to zero as s tends to zero. There is a direct deterministic proof of the strict condition below.

## 2. Exact strict-exchange test and new endpoint gate (101)-(102)

Fix strictly positive weights w_v and write w(S)=sum_{v in S} w_v. Let H be a minimum-weight red hitting set. For T outside a blue rectangle B define its eligible set

    E_B(T)={p in B : every red A containing p meets T}.

If H contains B and T has w(T)<w(E_B(T)), let C=E_B(T) and H'=(H minus C) union T. Every red clause formerly hit in H minus C is still hit. Any other red clause was hit at a point p in C and therefore meets T. Thus H' is a red hitting set, yet w(H')<=w(H)-w(C)+w(T)<w(H), a contradiction. This argument does not need opposite linearity; it is used for (100) and for the equivalent competitor description with A minus B.

Call B w-incompressible if

    w(E_B(T)) <= w(T) for every T outside B.                    (101)

This is equivalent to saying that no nonempty C subset B admits a strictly cheaper red competitor transversal outside B, because any such C is a subset of E_B(T) and weights are positive. Every blue clause violated by any minimum-weight red hitting set is w-incompressible. Let Q_w be this family. For a near-relation endpoint cover Z, actual maximum order forces

    tau({V(B): B in Q_w}) >= t-|Z|.                            (102)

Indeed choose any minimum-weight red hitting set and remove a transversal of Q_w. Every red clause is killed and every blue violation was hit by that transversal, contradicting maximum order if the total is below t. Equivalently by selected-witness Hall, the union of Q_w interface pairs contains a matching of size at least t-|Z| (the transversal of a vertex cover of that union hits every Q_w clause). A stronger gate keeps only the blue rectangles contained in SOME global minimum-weight red hitting set. That family is a subset of Q_w, possibly strict.

For unweighted w, if every p in B has a finite competitor transversal T_p outside B, (101) implies |union_{p in C} T_p| >= |C| for every C subset B. Hall thus gives distinct competitor representatives for every choice of the T_p. This is a dual Hall condition on opposing clause blockers rather than the old/new selected-witness matching. It is conditional on existence of the T_p: red singleton clauses make this false for that p and cannot be dropped. A single common competitor that hits ALL incident red clauses for two distinct p compresses B immediately. No count of duplicate retained witnesses occurs.

## 3. Graph-specific row/column thin exchange gate (103)

For actual rectangles B=D x F, any red rectangle A through p=(e,w) intersects B only at p. If A has old side {e}, its competitors all lie in row e outside F. If A has new side {w}, all lie in column w outside D. If each row e has a competitor set T_e hitting all row-thin red constraints incident to any p in that row of B, and each column w has a competitor set T'_w hitting all column-thin constraints through its column of B, and T_* hits all remaining thick red clauses meeting B, then their union is a simultaneous competitor transversal outside B (assuming the sets are outside B). The only obstruction of width one is a singleton, for which the hypothesis cannot hold. In particular B is compressible whenever

    sum_e |T_e| + sum_w |T'_w| + |T_*| < |D||F|.                (103)

For a rectangular subblock C of B the same statement works with its rows and columns, keeping all competitor sets outside B. In the pure thin case with one shared competitor per active row and column and no thick clauses, any block with area greater than perimeter is excluded from every minimum red hitting set. This is a precise way to exploit shared thin competitors simultaneously rather than proving each marginal cap separately. The hypothesis is NOT established for actual extremal graphs at separated scales. In particular a uniform small hitting set for thick competitors, or the required thin shared-transversal property, does not follow from the rectangle size bound. It must be proved from Ramsey structure.

## 4. Computational validation

The self-contained test enumerates all minimum-cardinality red hitting sets and all outside-B competitor subsets on the same 1,000 actual noncopy Paley17 residual samples. It checks that every strictly compressible B is absent from every minimum red hitting set, tests the tighter global-minimum support gate and exact endpoint cover against independent DPLL, and compares against priority/independent uniform capped bounds. Exact results:

```json
{
  "stats": {
    "cases": 1000,
    "nonempty": 476,
    "orientations": 2000,
    "blueEvents": 2472,
    "strictlyCompressible": 22,
    "noncompressibleNotTight": 424,
    "minimumRedHittingSets": 2579,
    "outsideTransversalVisits": 417552,
    "uniformExchangeExact": 956,
    "uniformTightExact": 973,
    "exchangeBetterThanBothCapped": 2,
    "exchangeBetterThanBothInteger": 0,
    "tightBetterThanExchange": 17
  },
  "examples": []
}
```

There is no universal dominance claim. These finite samples are not an asymptotic theorem. The next missing result is an actual separated-scale construction of weights and local competitor transversals forcing a charge below t-|Z|, or a new cross-scale method. The original value and convergence holes remain.
