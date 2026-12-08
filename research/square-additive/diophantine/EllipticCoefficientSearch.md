# Elliptic coefficient searches on the marked five-column rectangles

One elliptic presentation for each of the 3,596 marked five-column charts was searched at coefficient bounds $(43,43,43,17)$, outside the previously tested bound-10 interior. There were 41,089,916,952 coefficient vectors up to simultaneous sign. The modular sieve retained 493,541 candidates. Exact rational relations and further independent prime images reduced these to 5,903 rational evaluations. All recovered offsets were among the four marks of their source chart.

The compact `marked-census.jsonl.gz` contains 3,596 ordered records with their five integer column roots, four exact rational offsets and first provenance. `marked_census.py` checked all 71,920 cells by separate integer square-root tests of reduced numerators and denominators. The compressed SHA-256 is `f6aff9d3e5ee6cf649012e61bbc8db7ad86ef5f7f9c9959e2e17f8d8f0262053` and the uncompressed SHA-256 is `e8a5c8281839b2bb9de671bda41cd887534ba63c91e2e905a0c22e1c758f83ce`.

## What the coefficients describe

Let $c_0$ be the least of the five columns and choose two positive gaps $l,r$ to other columns. Any valid offset $t$ gives $X=t+c_0$ and a rational point
$$P=(X,\sqrt{X}\sqrt{X+l}\sqrt{X+r}),\qquad E:\ Y^2=X(X+l)(X+r).$$
Four known offsets give four marked points $P_1,\ldots,P_4$. Form $T=\sum n_iP_i$ using the usual chord-and-tangent group law, inspect its $X$-coordinate and also $lr/X$, the $X$-coordinate after translation by $(0,0)$. A finite candidate survives exact verification only if its proposed offset gives five rational squares. Distinct known offsets are excluded from the new-witness count. Every proposed new five-by-five is cleared to exact integers and independently checked in all 25 cells. A coefficient search covers only the marked subgroup and its examined translates.

The all-chart search uses the two least positive gaps. The exterior shell omits every vector with $\max |n_i|\le10$. Negating all coefficients preserves $X$. A smaller separate run tested all six choices of two gaps on charts with IDs 3540 through 3595, at bounds $(31,31,31,11)$ with the same inner exclusion. It found no new fifth in 933,508,800 vectors across 336 presentations. The reports are in `elliptic-coefficient-records.tar.gz`. Their numerical domains overlap in the first presentation of the last 56 charts.

## Modular and exact verification

For each prime $p$ used in a presentation the coefficients are integral at $p$ and $p\nmid 2lr(l-r)$. The cubic has good reduction. Rational points reduce to the finite group over $\mathbf F_p$, and this map commutes with addition. An affine coordinate with denominator divisible by $p$ reduces to the point at infinity. Finite residue tests check the five required shifted squares. Infinity and a pole of $lr/X$ are deferred. For every modular starting point the native program precomputes a bitset over the third coefficient. Bitset intersections span the entire coefficient interval simultaneously. Further good primes independently reject survivors before rational group addition. Every coefficient relation used to avoid a duplicate large multiplication is checked by exact rational addition to the identity.

The arbitrary-gap control tests exhaust both signed finite boxes by a second Python implementation. They plant the nontrivial vector $(2,-1,1,2)$ and arrange valid target shifts for each torsion branch. An unshifted three-generator control and two translated controls use the same procedure on all 364 or 729 test coefficients. These synthetic control constraints verify the algorithms and supply no five-by-five witness.

## Larger boxes on the seven reciprocal square-legged families

The 14 zero-corner charts in the preceding checkpoint form seven reciprocal pairs. Choosing two of the four nonzero fixed legs gives 42 concordant-form presentations. Each of the three known nonzero variable legs supplies a marked point. On these 42 presentations the bound-1200 signed box tested 290,667,031,200 coefficient vectors and both torsion choices. After 32 good-prime filters, 53,703 modular survivors remained. A further 48 good primes and exact marked-point relations left 166 rational evaluations. Each presentation recovered only its three known variable legs.

Each marked point has an explicitly constructed rational half. If its three factors have signed roots $a,b,c$ with $abc=-Y$, put $v=ab+bc+ca$. The candidate half has coordinates $(X+v,-Y-(a+b+c)v)$. The implementation verifies the curve equation and exact doubling before using any half. The bound-500 half-basis search tested 21,063,063,000 coefficient vectors. A separate search chose additional concordant points from Euclid parameters through 40,000 and applied positive shifts up to five times each selected point, using three halved marked directions. Its 250 cosets and bound-230 boxes tested 24,493,045,250 vectors. All recoveries were already marked. The subgroup independence and ranks of those additional points were not assumed.

## Replay

Use this directory together with `../../rational-fifth-row` on the Python module path. The native programs require C++17. The optional independent generator of concordant directions requires GMP. The following commands replay the catalogue verification, the synthetic tests and the all-chart exterior shell.

```sh
export PYTHONPATH="$PWD/../../rational-fifth-row"
tar -xzf elliptic-coefficient-records.tar.gz
python marked_census.py marked-census.jsonl.gz
g++ -O3 -std=c++17 marked_four_lattice.cpp -o four
python marked_four_controls.py --census-file marked-census.jsonl.gz --binary ./four --out controls.json
python marked_four_lattice.py --census-file marked-census.jsonl.gz --start 0 --stop 3596 --pairs 0 --bound 43 --depth 17 --exclude 10 --digest-only --binary ./four --out all-first
g++ -O3 -std=c++17 pyth_elliptic_box.cpp -o three
python pyth_box_controls.py --source zero-corner-charts.json --binary ./three --out three-controls.json
python pyth_elliptic_box.py --sources zero-corner-charts.json complete-zero.json --binary ./three --bound 1200 --primes 32 --extra-primes 48 --out fixed
```
