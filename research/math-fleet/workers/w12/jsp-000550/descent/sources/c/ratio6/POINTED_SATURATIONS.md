# Three elliptic control subgroups for coefficient six

For each of the three pointed root classes, the full saturation of its two explicit elliptic controls has only the two rational directions in the table. The term saturation includes a point whenever a nonzero integer multiple lies in the given subgroup, including every torsion translate.

| Root class | Directions \(t=y/x\) in that saturation | Signed residue tuples | Unit logarithm minor modulo 173 |
|---|---|---:|---:|
| 0 | \(0,\infty\) | 1,168 | 160 |
| 40 | \(-3/10,6\) | 1,280 | 99 |
| 43 | \(-16/9,4/3\) | 1,408 | 20 |

The rational genus-two Jacobian has rank six, and class 40 is already excluded independently of its elliptic rank. Classes 0 and 43 still require control of the rational directions outside these saturations. The fourth class, 3, lacks a rational origin on its quartic. [Genus-two rank and unconditional class-40 exclusion](mask40/MASK40_EXCLUSION.md)

## Fields, coordinates and points

Use the monic sextic \(H(T)=81D(T/3)\) from the rank proof; initially \(T=3t\). The reduced pair-sum resolvent constructs the field \(K\) fixed by the stabilizer of an unordered pair of the six roots. It has degree 15, signature \((3,6)\) and discriminant \(62279852455341178954446240000000000000000\). Factoring over \(K\) gives the monic quadratic \(Q\) and complementary quartic \(V\). If \(g_m\) is the representative of root class \(m\), let \(\delta_m\) be its two-root norm. Taking the two-root product of the six squareclasses at a possible slope kills the common rational scalar. Thus the slope lies on \(w^2=V(T)/\delta_m\), in the appropriate projective chart.

For the computations put \(s=969/(T-1)\). Homogenize each binary form by substituting \((T:1)=(s+969:s)\), which sends original infinity to zero. Let \(Q',V'\) denote the new forms in \(s\). The two controls in each row have integral abscissas \((-969,0),(-510,57),(-153,323)\) respectively. For each pair \((a,b)\) the program checks \(\delta_m/Q'(a)\) is square in \(K\). Put \(d=Q'(a)\), and expand the translated quartic \(g(Z)=V'(a+Z)/d=AZ^4+BZ^3+CZ^2+DZ+q^2\). One sign above \(a\) is the elliptic origin; the opposite sign is the first generator \(P_1\). The chosen square root above \(b\) gives \(P_2\), and its opposite gives \(P_1-P_2\). The algebraic square roots and all coordinates are exported as rational polynomials in the displayed degree-15 primitive element. The elliptic discriminants are nonzero and their \(j\)-invariants have degree 15. The forward and inverse maps are implemented and checked for both generators in each class. [Quartic–elliptic maps and logarithm argument](../ratio2-controls/CONTROL_SATURATIONS.md)

## Common directions at 173

At 173 the sextic Frobenius has cycle type \((1,1,1,1,2)\), giving seven degree-one pair-field embeddings. All seven elliptic reductions have good ordinary-prime denominators in the logarithm calculation: the elliptic orders, leading coefficient and base ordinate are units, as checked in jets.gp. The two normalized generator logs have a unit determinant on two embeddings. Hence the two points are independent and every point of their saturation has common integral 173-adic coordinates in their log span. This includes any possible 173-primary index.

Enumerate the full projective residue line, with both quartic signs at each of the seven embeddings and the single sign at a branch. The three cases have 11, 10 and 11 common residue directions. The first two digits of the coordinate equations use the quartic expansion of the inverse elliptic map in the local logarithm; the integral chart, reciprocal chart and branch chart formulas are the same as in the linked proof. At every residue tuple the finite-field elimination solves for the two common log coefficients and one common direction digit, including any linear kernel before testing the second digit. Each row has exactly four surviving signed tuples, occupying its four known signed controls. The derivative matrix is of full column rank at each. Two lifts in a single tuple would have their first nonidentical digit in its zero kernel. Exact signs and generator coefficients are independently bound to those four tuples in bind.py. The enumeration includes branches and projective infinity.

## Integer lifts

At \(t=-16/9\) the two solutions for \(x^2\) are \(81/49,324/409\). At \(t=4/3\) they are \(9,36/31\), giving only the positive centers \((3,4)\), which overlap. At \(t=-3/10\) the values are \(400/101,300/283\); at 6 they are \(0,5/37\). At zero the possibilities are \(4,1\), with later center zero. Original projective infinity forces earlier center zero. Thus the three saturations contain no positive disjoint collision. Proving a global rank upper bound two for each of the two open pointed curves would suffice to extend the saturation theorem to their entire rational groups. No such bound is obtained here. The anchorless class also requires its own argument.

## Replay

Use PARI/GP 2.17.2 and Python 3.

    sha256sum -c POINTED_SHA256SUMS
    gp -fq -s 512M ../next-ratio/fields.gp pair.gp prime173.gp jets.gp > /tmp/c6-jets173.txt
    cmp /tmp/c6-jets173.txt jets173.txt
    python3 ../ratio2-controls/finite_directions.py /tmp/c6-jets173.txt > /tmp/c6-intersection.json
    cmp /tmp/c6-intersection.json intersection173.json
    gp -fq -s 512M ../next-ratio/fields.gp pair.gp export.gp | sed -n 's/^ALGEBRA //p' > /tmp/c6-algebra.json
    cmp /tmp/c6-algebra.json algebra.json
    python3 bind.py /tmp/c6-jets173.txt /tmp/c6-intersection.json | cmp - binding.txt

All GP invocations should produce empty stderr.
