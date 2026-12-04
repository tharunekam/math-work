# The unordered \(3+3\) field for the ratio-two descent

The field obtained by partitioning the six roots into two unordered
triples has degree ten, discriminant \(-26374445800000000000\),
signature \((4,3)\), ordinary class number \(2\), and \(S\)-class
number \(1\) for \(S=\{2,3,5,509\}\). Both the ordinary class group
and a full set of six fundamental units are unconditionally
certified. The regulator computed numerically is approximately
\(9{,}669{,}040.4555713223462430480\). Its decimal expansion in
the receipt is an approximation; the recorded units are exact.

## Construction directly from the sextic

Let \(\alpha_1,\ldots,\alpha_6\) be the roots of
\(f(z)=z^6+10z^4-10z^3+4z+10\). Their sum is zero. For each unordered
partition \(\{A,A^c\}\) into triples, the algebraic integer
\(s_A=(\sum_{i\in A}\alpha_i)^2\) is independent of the choice of
triple. The independent Python program constructs multiplication by
\(z\) in the basis \(1,z,\ldots,z^5\) and its additive action on
\(\bigwedge^3\mathbb Q^6\), acting on each of the three slots in
turn. Over the splitting field its twenty eigenvalues are exactly
the sums of the triples. They occur in pairs of opposite sign.
Consequently its characteristic polynomial is \(R(T^2)\), where
\(R\) has the ten squared sums as roots. All coefficients were
computed with exact integer matrices and the characteristic-zero
trace recurrence:
\[
\begin{aligned}
 R(X)={}&X^{10}+60X^9+1500X^8+20360X^7+150360X^6+463632X^5\\
       &-186140X^4-477600X^3+10448160X^2+8960960X+2005056.
\end{aligned}
\]
PARI verifies irreducibility and an exact change of primitive
element to the smaller field polynomial
\[
 x^{10}-5x^8-100x^7-235x^6-300x^5+405x^4
 +1270x^3-70x^2-750x-270 .
\]
The degree-ten irreducibility also ensures the ten squared sums
are distinct. In the known \(S_6\) splitting group the stabilizer
of a squared sum is therefore precisely the stabilizer of its
unordered partition. This identifies the desired field. The
discriminant was computed from its maximal order and the signature
also checked by Sturm's theorem. The independent discriminants
satisfy
\[
 (-26374445800000000000)(-407200000)
   =10739674329760000000000000000 ,
\]
as predicted by the relation between the pair, sextic and partition
fields.

## Ordinary and \(S\)-ideal classes

The same PARI/GP 2.17.2 BNF passes both the class-quotient-only
certificate and the full certificate. Its ordinary class group
is cyclic of order two and its roots of unity are \(\pm1\).
For each of the 13 primes over \(S\), the script obtains
\(\mathfrak q=(a)\mathfrak g^v\) and verifies the equality of
fractional ideal HNFs, with \(\mathfrak g\) the certified class
generator. The receipt specifies every \(a\).

| Rational prime | \((e,f)\) for the primes above it | Ordinary class indices |
|---:|---|---|
| 2 | \((4,1),(6,1)\) | \(1,1\) |
| 3 | \(4\times(1,1),3\times(1,2)\) | \(1,1,1,1,0,0,0\) |
| 5 | \((10,1)\) | \(0\) |
| 509 | \((2,1),(2,2),(1,4)\) | \(0,0,0\) |

Either dyadic prime already generates the full ordinary class
group, proving that inverting \(S\) makes the \(S\)-class group
trivial. In particular the dimension of the degree-ten
\(S\)-squareclass space is \(4+3+13=20\).

The six fundamental units are encoded as integer numerators in
ascending degree divided by positive integer denominators in the
displayed reduced power basis. They and the root-of-unity order
are available in the machine-readable receipt for independent
real and complex regulator computations.

## Reproduction

Run from this directory using PARI/GP 2.17.2.

    python3 resolvent.py | cmp - resolvent.json
    python3 verify.py --gp /path/to/gp | cmp - degree10.json

The second command recomputes the exact resolvent, checks that it
is the one supplied to PARI, reconstructs the field there, verifies
all principal-ideal identities, and runs both BNF certifications.
