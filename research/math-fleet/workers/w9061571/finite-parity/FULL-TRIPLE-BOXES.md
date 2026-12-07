## Exact boxes for two distinct representations

The registered representation distinguishes the full ordered triple. Two witnesses may use the same triangular index. For all ordinary inputs through 1,000,000, counting triples gives **83** coordinatewise minimal boxes. The earlier certificate for different triangular indices, which handles the three small cases separately, gave 84.

The difference occurs at fourth-power bound 30. At bounds `(X,Y,Z)=(30,1282,910)` and `(30,1356,894)`, exhaustive integer enumeration gives exactly two representations of 997170.

$$
  997170=27^4+456\varphi(456)+T_{894}
        =15^4+1035\varphi(1035)+T_{894}.
$$

Both boxes contain 3, 5, 480 and 997170 as their only inputs with at least two representations that all share one triangular index. All other inputs outside the fifteen registered exceptions have multiple triangular indices. Each of the fifteen exceptions has its unique representation inside every one of the 83 minimal boxes, fulfilling the positive-representation conjunct throughout. The first box contains 29,157,162 triples and the second 29,325,292.

The two new minimal boxes displace the former minima `(30,1282,948)`, `(30,1362,894)`, and `(31,1356,894)`. Every other minimum survives. In the independent check for each fixed fourth-power cap, the complement of the monotone union of feasible boxes has finitely many maximal elements. For each of the resulting 130 maximal non-covering boxes the certificate names an integer and lists its at most one representation inside that box. Completing a square in the triangular index verifies all candidates. For X below 18 the only witness for 992130 has x=0, y=573 and z=1244. Two direct sweeps over all 38,942,615 triples with X at most 30 gave the same ten planar corners in the two orders, Y ascending and Z ascending. The supplied compact replay uses just the two new positive boxes, the earlier positive data, and explicit arithmetic counterexamples everywhere else.

Run `node full-triple-boxes.cjs` next to `optimal-witness-boxes.cjs` and the previously verified `three-coordinate-bounds.json`. All caps and counts concern the finite registered task. The stock Lean source and its verification receipts are tracked separately.
