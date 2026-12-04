# Independent proof of odd ordinary class numbers in the ratio-two degree-15 fields

Both the pair field \(P\) and the matching field \(M\) have odd ordinary
class number. Consequently their \(S\)-class groups are odd for every
set \(S\). The outer degree-six field \(B\) has ordinary class number
exactly two. The argument does not determine either degree-15 class
number exactly, certify a complete unit basis there, or provide the
remaining degree-36 input to the elliptic rank calculations.

## Arithmetic and character identities

Let \(A\) be the natural sextic field and \(C\) the unordered
\(3+3\) partition field. The checker recomputes the inner-pair sum
resolvent. For the matching and outer fields it replays the modular
resolvents from the six roots and checks the archimedean coefficient
bound on the computed representatives as well as on the true
polynomials. The certified degree-ten construction supplies \(C\).
It recomputes all five discriminants and signatures from the given
field polynomials.

| Field | Signature | Signed discriminant |
|---|---:|---:|
| \(A\) | \((0,3)\) | \(-407200000\) |
| \(B\) | \((4,1)\) | \(-26374445800000\) |
| \(C\) | \((4,3)\) | \(-26374445800000000000\) |
| \(P\) | \((3,6)\) | \(10739674329760000000000000000\) |
| \(M\) | \((7,4)\) | \(695611391257137640000000000000000\) |

For representatives of all eleven conjugacy classes in \(S_6\),
the checker counts fixed natural points, one-factorizations,
unordered \(3+3\) partitions, duads and perfect matchings. Thus
its table verifies \(\chi_P+1=\chi_A+\chi_C\) and
\(\chi_M+1=\chi_B+\chi_C\). Equality of complex permutation
characters gives isomorphic representations. The corresponding
Dedekind zeta identities hold also at ramified primes because
Frobenius has the same determinant on the inertia-invariant spaces.

Every field in the table has two roots of unity: four have real
embeddings, and the fifth, \(A\), has a fully certified unit group.
Taking residues at 1, the factors
\(2^{r_1}(2\pi)^{r_2}/(w\sqrt{|D|})\) cancel, including the factor
for \(\mathbb Q\). Indeed the signed discriminants multiply as in
the table, the signatures add on both sides when \(\mathbb Q\) is
included, and all the root-of-unity orders including \(w_{\mathbb Q}\)
equal two. We obtain
\[
 h_P R_P=h_Ah_C R_A R_C,\qquad
 h_M R_M=h_Bh_C R_B R_C.
\]

We re-ran full certification of \(A\) and verified each supplied
unit's coordinates in the fundamental basis by exact algebraic
identities. The change-of-basis determinant is a unit. For \(C\), all
six unit vectors equal the fully certified ones in the degree-ten
packet. Hence \(h_A=1,h_C=2\) and both small regulators here are
the true regulators. For \(B\) we independently re-ran the class-only
certification, yielding \(h_B\mid2\).

## What unit independence proves

For any field write \(R'_F\) for the regulator of the listed units
and \(I_F=R'_F/R_F\). Every input unit has the identity fractional
ideal, as checked in its actual number field. Each regulator has a
proved positive lower bound, so these units, together with \(-1\),
generate a finite-index subgroup of the full unit group. For \(P\)
and \(M\) the checker obtains respectively nine and eleven independent
quadratic-character rows on these units including \(-1\). Each row
comes from a simple root modulo a prime where all denominators are
units and all reductions are nonzero. Every combination that was a
square in the field would lie in the kernel of all the rows.
The rows have trivial common kernel. Since any square root of a unit
in the field is a unit, Smith normal form on the free unit lattice
shows that \(I_P\) and \(I_M\) are odd. No class-group value for a
degree-15 field enters this argument.

## Rigorous regulator computation

The frozen producer verifier isolates roots by Rouché's theorem
using Taylor coefficients with exact Gaussian-integer numerators,
encloses all unit logarithms using a rigorous positive
\(2\operatorname{atanh}\) series, and encloses determinant cofactors
using integer intervals. Its geometric-tail estimate is valid on
\(0\le t\le1/3\). Bounds in the real rows divide by two because the
input was the logarithm of squared magnitude, while the complex
rows correctly keep that logarithm.

Our separately implemented checker uses the same input centers and
unit polynomials, with different validation and numerical operations.

1. It takes complex disks of radius \(16/B\) for \(B=10^{320}\).
   A bound for the quadratic remainder using the absolute coefficient
   sum of \(f''\) verifies \(|f(z_0)|+\tfrac12r^2\sup|f''|
   <r|f'(z_0)|\). All disks are disjoint. Rouché gives exactly
   one zero per disk, and conjugation identifies the real roots.
2. Homogeneous integer Horner evaluation at the centers and the
   mean-value bound using the absolute coefficient sum of the
   first derivative enclose every unit's squared magnitude.
   For their logarithms a decimal approximation chooses rational
   endpoints. Each endpoint is independently validated by bounding
   its exponential via range reduction, a positive Taylor
   series with a geometric tail, and repeated outward squaring.
   No accuracy assumption on the decimal approximation is needed.
3. It deletes the first embedding row, forms an integer midpoint
   matrix at scale \(10^{120}\), and computes the determinant using
   fraction-free elimination. A uniform entry error \(e\) and
   absolute entry bound \(L\) perturb an \(r\)-by-\(r\) determinant
   by at most \(r!\,r e L^{r-1}\), by telescoping the product terms.
   This independently encloses all five regulators. Each interval
   meets the corresponding interval from the producer.

For the pair field the numerical ratio is \(h_P/I_P=2R_AR_C/R'_P\).
For the matching field it is
\[
 \frac{2I_B h_M}{h_B I_M}
   =\frac{4 R'_B R_C}{R'_M}.
\]
Both proved intervals contain one and differ from it by less than
\(10^{-100}\). The outer regulator need only satisfy \(R'_B<124000\)
and a sufficiently large positive lower bound for \(R_B\).

## Exact rational reconstruction

Every ideal class contains an integral representative of norm at
most \(B_F=(4/\pi)^{r_2}(d!/d^d)\sqrt{|D_F|}\). The number of ideals
of norm up to \(B_F\) is bounded by \(B_F^2\zeta_F(2)\). At each
rational prime the Euler factor is at most the \(d\)-th power of
the rational one, and \(\zeta(2)<2\). Consequently at degree 15
the ordinary class number is bounded by
\(H_F=2^{15+2r_2}|D_F|\). This bounds the actual ideal class number
independently of any conditional PARI class-group computation.

For the outer field omit the complex row of its logarithm lattice.
If all four real logarithms have absolute value below \(10^{-5}\),
the product formula bounds the modulus of both complex conjugates
by 2, and all six embeddings have modulus below 2. A real factor
of the nonzero integral norm \(N(u^2-1)\) then has magnitude below
\(3\cdot10^{-5}\), and each of the other five has magnitude at most
5. Their product would be less than one. Thus only \(u=\pm1\)
can occur. Minkowski's convex-body theorem applied to the open
logarithm cube gives \(R_B\ge10^{-20}\) in this normalization. This
conservative bound suffices. The producer's stronger \(10^{-4}\)
bound also follows by multiplying the four small real factors
simultaneously and bounding the two conjugate complex factors.

Both enclosed rational ratios exceed \(1/2\). For the first, \(I_P\)
is less than \(2H_P\). For the second, even keeping the unreduced
denominator \(h_B I_M\), that denominator is less than
\(4\,H_M\lceil10^{20}R'_B\rceil\). The respective denominators
are below \(3\cdot10^{36}\) and \(3\cdot10^{65}\). Any nonunit
ratio \(a/b\ne1\) differs from one by at least \(1/b\). The verified
intervals therefore force both rational ratios to equal one
exactly. It follows that \(h_P=I_P\) is odd and
\(I_M=(2/h_B) I_B h_M\). All factors on the right are positive
integers. Since \(I_M\) is odd and \(h_B\mid2\), we obtain
\(h_B=2\) and both \(I_B\) and \(h_M\) odd. Quotienting by
classes of primes in \(S\) preserves odd order.

## Replay

Run from this directory with the original relative layout.

    python3 review.py --gp /path/to/gp | cmp - review.json

The program uses exact integer arithmetic and PARI/GP 2.17.2 for
field and ideal operations. Its receipt records the certified
input hashes, character tables and local witnesses, rational
class-number and denominator bounds, and the interval conclusions.
