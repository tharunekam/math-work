# A small Weierstrass model of the coefficient-two, root-class-seven elliptic curve

The model in search_curve.json has coefficient integral-basis heights 1, 1, 1, 195 and 4303 in the fixed degree-fifteen pair field. The four coordinates in curve_change give the exact PARI Weierstrass change from the original curve in pair.gp. For the recorded (u,r,s,t), the map from new to original coordinates is (u²x+r, u³y+s u²x+t). Each field element uses a positive denominator followed by its numerator vector in pairnf.zk.

A finite search in affine rank-fifteen lattices selected by Kummer characters at the eleven places above three recovered three abscissas. Their abscissas, relations and matching masks are included as positive controls for future searches. Write H₁,…,H₅ for the saturated generators in field36-work/halves.txt in their recorded order and signs. The three abscissas belong respectively to −H₂, −H₁+H₂+H₃ and −H₁+H₃. To transfer the previously certified true-local/control labels to these H generators, add the anchor label to the third and fourth labels. The stored true-local points for those two slots are H₁−H₃ and H₁−H₄.

The verifier evaluates the exact curve change, verifies the original points and checks the group-law relation on each recovered abscissa. With the PARI 2.17.2 runtime library path set, run python3 verify_search_curve.py --gp /absolute/path/to/gp. Its stdout reproduces search_curve_replay.json.

The three points belong to the known rank-five subgroup. This packet furnishes exact search models and controls. Global rank and the remaining positive-disjoint coefficient-two case are open.
