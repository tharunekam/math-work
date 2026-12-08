# Five concyclic sites with eight distinct internal chord lengths

In a proposed order-at-least-17 counterexample to Erdős 132 with at most eight distances, no five concyclic sites determine eight distinct chord lengths. This is an ordinary computer-assisted theorem. The native Lean receipt b8ba703e9eeef822ccd655074d8472555bd498a2 verifies three geometric prerequisite modules. The finite resultant and interval census below uses Python-FLINT and Node.

The last host consists of unit points p, its conjugate, q, its conjugate, and R. Five earlier two-parameter eight-chord hosts are closed at d54a9016d5130f9336ed6fdccd431cd687deba43. The established circle and line bounds allow five sites on this circle and four sites on the reflection axis, hence at least eight sites off both. The previous four-fixed, three-fixed, zero-fixed and coincident-spoke exclusions leave only the 1,104 four-distinct-spoke words enumerated in ../five-circular-eight-three-two-fixed/distinct/COVERAGE.md. Each full ordered word determines at most one site for fixed p,q,R by three-anchor trilateration.

For each of the 384 one-fixed and 720 two-fixed words, intersect the necessary projected minimal-polynomial lists from all available reversals and exchanges of the two conjugate pairs. The input projections treat every unresolved curve as unconstrained. The merger requires a finite trace support on both axes for every word that remains possible. Transformed lists give 3,946 distinct polynomials, 182,792 polynomial pairs supporting any word, and exactly 12,371 pairs supporting eight or more. The sourceBlobs field of table.json pins all 153 input files byte-for-byte. The fractions in the fifth-phase quadratic never use a vanishing leading or constant coefficient on an admissible board by b0565ecc4fefcbd48020da2b549fb43591bdb430 and 09de285443a9b52e1289d2e167598cf7dc1c237c. Generic and identically vanishing remainder branches are included separately in mixed-spoke-rational-projection.py.

Isolate every real trace root in (-2,2) and test both relative signs for the imaginary parts, using complex conjugation to choose nonnegative imaginary part for p. This gives 197,384 ordered signed root bindings. Exactly 9,032 have doubly torsion core phases (the finite torsion theorem applies), and 848 identify the conjugate pairs up to sign, contradicting the distinct/nonantipodal host assumptions. In 187,432 bindings at most seven words can hold at any common fifth pin. Each word gives a line for the unit fifth pin, and its intersections are retained only if interval checks allow all four anchor distances and at least one fifth spoke. Overlapping closed rectangles are counted with unique word IDs. Unresolved geometries count as wildcards.

The remaining 72 bindings are tested against their eight-distance palettes. For each potentially feasible fifth-pin box, trilaterate all simultaneously possible word sites, include their reflections as an overestimate, add the possible axial sites, and color the mutual distance-compatibility graph to bound its clique number. The maximum is ten sites beyond the five anchors. A counterexample needs twelve. There are zero unresolved bindings. The combined grade includes configurations mixing the one- and two-fixed words.

For comparison the single-fixed-only inventory excludes eight such points already at the word stage: 67,792 signed bindings, 4,608 double-torsion, 144 collisions, 63,040 direct word cuts. The combined grade does not depend on that separate computation.

Run from the geometry directory with Node, Python 3 and python-flint 0.9.0. With F=five-circular-eight-three-final, rebuild the frozen table, isolate its roots, recheck every interval row, and bind the results:

```sh
F=five-circular-eight-three-final
node bind-common-mixed-table.js . /tmp/erdos132-table.json "$F/table.json"
cmp /tmp/erdos132-table.json "$F/table.json"
python common-mixed-trace-roots.py "$F/table.json" /tmp/erdos132-roots.json
cmp /tmp/erdos132-roots.json "$F/roots.json"
for i in $(seq 0 150 12300); do
  node common-mixed-trace-population.js "$F/table.json" "$F/roots.json" "$i" "$((i+150))" /tmp/erdos132-rows.json
  cmp /tmp/erdos132-rows.json "$F/rows-$(printf %05d "$i").json" || exit 1
done
python common-mixed-outcome.py "$F" | cmp - "$F/outcome.json"
```

The five-concyclic seven-internal-chord companion is 54c73e71663eac8ba6a907b94c17eb7d15d3adb7. Together these results cover all five-concyclic sets with seven or eight internal chord lengths under the stated counterexample hypotheses.
