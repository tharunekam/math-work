# A direct sparse trace certificate for the signed terminal comparison

Let F be the last word sphere of the registered four-mark graph on SL₂(ℤ/n), and let Y be its marked bilateral exterior. Every point in Y lies in the penultimate sphere. The following computable lower bound on |Y| uses only the two frequency tables of (t,c) and (t,y), where t=a+d, y=b−c for g=[[a,b],[c,d]]. No matrix position, primitive-column frequency, or adjacent-sphere population is needed in evaluating the bound. The same estimate applies to other inversion- and D-conjugation-invariant subsets with the stated triangular symmetry.

Use the trace-cell inequalities of trace-conjugacy-sphere-bounds.md, with three refinements.

1. The exact condition for Tᵏ to commute with g is k c = k(d−a)=0 modulo n. Its conjugation orbit therefore has length n/gcd(n,c,d−a). From (d−a)²=t²−4−4bc the denominator divides gcd(n,c,t²−4). The simultaneous left/right images of an m-element subset of (t,c) consequently contain at least m+1 points whenever n/gcd(n,c,t²−4) does not divide m. This strengthens the use of the additive order of c alone. For S-conjugation a fixed point requires t²+y²=4. If this congruence fails, an odd population again gives an extra image. This last implication applies to even moduli too.
2. At c=0 and fixed t, each admissible a describes a full right T-cycle. Its d=t−a is fixed, a is a unit, and the free b ranges over all n residues. In a nonempty partially occupied n-cycle of k points, the two right translation marks give at least min(2,n−k) new points. Across any number of such cycles with total mass m and m mod n = r>0, there are therefore at least min(2,n−r) exterior points. Indeed, if the total exterior were only one, exactly one cycle could be partial, with exactly one missing position. If t²≠4, the symmetry g↦Dg⁻¹D pairs these rows by a↔d without a fixed row. The paired rows have identical b-occupancy and equal size. Apply the preceding argument to one row from each pair using total m/2, and double the lower bound. Add the resulting improvement at its exact trace t and lower-left coordinate zero. The inverse and D symmetries hold for every complete original ball, tail, and sphere.
3. Let q divide n. If all first lower entries c are zero modulo q>1, every matrix reduces to upper triangular, and right multiplication by S sends its lower-left entry to the unit d. This gives an injective exterior copy. If all c and all y are zero modulo q, then b is zero as well and the reduction is diagonal. The right S image and right T image are disjoint exterior copies. If q>2, the right T⁻¹ image is a third disjoint copy. On a diagonal residue its upper-right coordinate is −a, compared with a and the same invertible upper-left entry for right T, while the S image has zero upper-left coordinate. All required gcds are available separately from the projected supports.

The certificate takes the largest of the trace-layer sum and these congruence bounds. It does not impose a population threshold. In particular it handles the archived n=111 terminal set of 24 using only its support congruence modulo 37.

## Tests on the original marked graph

For the 187 archived odd terminal supports, all 187 satisfy the terminal comparison using this rule; 169 certificates are at least twice the terminal population and 61 at least three times. The smallest ratio is 18/16 at n=51. The rule was then applied without alteration to all 176 independently computed supports at the consecutive levels 1025 through 1200. Each compressed source packet was verified against its original uncompressed SHA-256 at commit d1c7421c3254f1bc1e7fcdb25f4eb5ab80c02762.

| Input sample | Levels | All certified | At least double | At least triple | Minimum certified ratio |
|---|---:|---:|---:|---:|---:|
| Earlier odd supports | 187 | 187 | 169 | 61 | 9/8 at 51 |
| Consecutive 1025–1200 | 176 | 176 | 174 | 134 | 10/7 at 1107 |
| Odd part of the independent sample | 88 | 88 | 86 | 61 | 10/7 at 1107 |
| Even part of the independent sample | 88 | 88 | 88 | 73 | 135/67 at 1166 |

| Level | Terminal population | Direct sparse certificate | Actual bilateral exterior | Actual penultimate population |
|---:|---:|---:|---:|---:|
| 1051 | 22 | 40 | 64 | 258 |
| 1107 | 14 | 20 | 32 | 60 |
| 1115 | 44 | 120 | 152 | 490 |
| 1135 | 76 | 172 | 260 | 790 |
| 1151 | 86 | 188 | 308 | 884 |

The first two entries are the only independent levels below a factor of two by this direct rule. The actual exterior can be smaller than the penultimate sphere, since a penultimate vertex can lack an outward neighbor. The trace inequalities alone already give the three displayed heavy comparisons, before the triangular and diagonal support alternatives.

Run `python verify-terminal-trace.py` beside terminal-trace-levels.json and terminal-trace-results.json. Its certificate function receives only the two projected tables. A separate audit computes the actual exterior from the original source matrices and compares it with the bound at all 363 levels; for the independent sample it also compares against each original signed penultimate coefficient. The result remains conditional on the supplied frequency data and leaves the all-modulus, all-radius unimodality problem open.
