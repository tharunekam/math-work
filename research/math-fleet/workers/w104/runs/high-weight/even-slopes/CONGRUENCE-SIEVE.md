# Torus congruence classes forced by the degree of a subfield

If s divides m with m/s odd, GF(2^(2s)) is a subfield of GF(2^(2m)), and its nonsplit conjugation is the restriction of the ambient conjugation. For any ambient exponent with residue −1 modulo 2^s−1 and residue r modulo 2^s+1, its restricted power has inverse base and that torus slope. A six-point obstruction on this small field excludes the whole ambient congruence family. This needs no restriction on the ambient binary weight, nor even an inverse restriction throughout GF(2^m).

For even s, the base inverse derivative at one already has four inputs. A trace-one pair gives an additional two at output one exactly when some nonidentity circle element u of order dividing 2^s+1 satisfies

    (u+u⁻¹)(u^r+u⁻r)=1.

For any fixed circle generator G, tabulate h_i=G^i+G^(−i) for 1≤i≤2^(s−1). These are precisely the distinct trace-one pair parameters. For each i whose h_i⁻¹ is another table value h_j, solve the two linear congruences ir≡±j modulo 2^s+1 and retain units. This generates all residues obstructed by an additional trace-one pair *specifically at output one*. Each retained row of output-one-residues.csv displays a witnessing i and the finite field basis. Detection takes essentially one pass over circle parameters for the four prime torus orders below.

| s | Torus modulus | Unit residues | Excluded residues at output one |
|---:|---:|---:|---:|
| 2 | 5 | 4 | 2 |
| 4 | 17 | 16 | 2 |
| 8 | 257 | 256 | 18 |
| 16 | 65537 | 65536 | 1990 |

For example, for all m≡2 modulo four, inverse-restriction powers with r≡±2 modulo five are ruled out already by GF(16); nonunits r≡0 fail separately. In degree four those r are Frobenius rotations with constant derivative. The residual r≡±1 cases restrict to inverse and need larger fields. The full inverse-only classifications at degrees 8, 16 and 32 can exclude additional classes on their respective odd-index lifts. The table isolates the exactly identified output-one witnesses and its generating procedure works at any even subdegree.

REAL-OUTPUT-MASS.md gives an independent test even when no special output is prescribed, valid for all choices of the two unit residues. It excludes every torus-Frobenius subdegree congruence r≡±2^j whenever gcd(2^j−s_base,2^s−1)>1, and gives the exact total population of all real derivative fibers.
