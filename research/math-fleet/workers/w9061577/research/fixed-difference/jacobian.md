# Rational fixed-difference obstructions

Write N=210768, A=6r²−2, j=a+b+1 and z=2c+1. The smooth projective cubic C_r is the homogenization of

    2j³ + z³ + A j − z − N = 0.

There is no rational point at infinity since 2 is not a rational cube. There are no geometric singularities at infinity in characteristic zero. At a finite singular point one would need 6j²+A=0 and 3z²−1=0. For |r|≥1 the former makes j nonzero purely imaginary while z is real and the equation would require (2/3)Aj−(2/3)z=N real. For r=0 both coordinates would have absolute value 1/√3, incompatible with N=210768.

## Flex tests

The ternary Hessian determinant divided by 24, at affine coordinates, equals

    6A j²z − 6jz² − 18N jz − 2j − A²z.

At infinity it becomes 6jz(Aj−z). The elementary checker tests every affine residue pair at a small prime, as well as the projective infinity condition A³+2=0. A rational flex would give a simultaneous residue zero of the homogenized cubic and Hessian at every prime after primitive integral normalization. For every 0≤r≤100 the receipt gives an explicit prime ≤59 where no such point exists. The same holds for negative r of the same magnitude. The separate Lean theorem no_integral_flex also covers every integer r, without finite-field conditions on a rational point's denominators: the Hessian forces z|2j, hence z|j for odd z, which the Lean square-quotient certificate excludes.

## From the Jacobian to the original cubic

Let E be the Jacobian, and H the rational divisor class of a line section. If C_r has a rational point P, then K=H−3P is a rational point of E. If E(Q) has rank zero and torsion order coprime to 3, multiplication by 3 on E(Q) is bijective. Thus K=3Q for some Q in E(Q); the point obtained by translating P by Q has triple divisor linearly equivalent to H. In the given plane embedding this says that it is a rational flex, contrary to the modular certificates on the indicated r range.

The same argument over any good residue field gives the precise local criterion

    reduction(K) belongs to 3E(F_p)  if and only if  C_r has a rational flex over F_p.

A flex does imply this membership by taking three times its difference from reduction(P). Conversely a third of reduction(K) translates reduction(P) into a flex. The degree-3 plane embedding has complete linear system H, so an effective triple point linearly equivalent to H is cut by a line. The curve and its Jacobian use good reduction here. The PARI implementation skips primes dividing the discriminant of the Jacobian model obtained from the original ternary form.

To obtain a global contradiction, the PARI routine enumerates representatives for E(Q)/3E(Q). It first requires the number of independent points from ellrank to equal its unconditional upper rank bound. Saturation through 3 then gives a subgroup of index prime to 3 after adjoining all torsion points. Coefficients 0,1,2 on the saturated free generators and all torsion points suffice (the torsion enumeration can represent a coset more than once). At each good prime the procedure explicitly triples all finite residue points and infinity. Representatives incompatible with the local flex condition are removed. Zero representatives prove that C_r(Q) is empty. A nonzero count reports the surviving necessary conditions only.

From this directory:

    node flex-primes.mjs | diff -u flex-primes-receipt.json -

From the worker root in PARI/GP:

    read("search/fibers.gp")
    read("research/fixed-difference/three-sieve.gp")
    w77DiffSieve(4,4)
    w77DiffSieve(8,1)
    for(r=0,40,w77DiffSieve(8782,r,137))

The two controls have exact integral points. For the first, the original square-pyramidal indices are (−56,−52,67), and for the second they are (−3,−2,3). Published native descent receipts determine which target differences have been excluded; this document does not assume any particular PARI output.

Sources: [PARI elliptic curve reference, including ellfromeqn and ellrank](https://pari.math.u-bordeaux.fr/dochtml/ref-stable/Elliptic_curves.html).
