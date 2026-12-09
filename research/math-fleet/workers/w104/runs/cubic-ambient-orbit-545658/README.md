# Weight-three unit exponents in degrees 54, 56, 58; subfield transfer

W23/W104 continuation. For a binary weight-three unit modulo 2^n-1, the three bit positions cannot all have the same parity, since otherwise the exponent is divisible by 3. For even n, rotate the unique minority-parity bit to zero. The normalized form is d=1+2^a+2^b, 0<a<b<n both odd. All unit orbits are covered exactly once.

| n | mixed-parity triples | nonunits | explicit six-input exclusions | classical positive |
|---|---:|---:|---:|---|
| 54 | 351 | 100 | 250 | Kasami 13 |
| 56 | 378 | 123 | 255 | none |
| 58 | 406 | 7 | 398 | Kasami 13 |

The positives use established Kasami theory, not new Lean verification. The independent coverage script enumerates every three-element bit subset and compares the resulting unit orbits with the certificate keys and classical family orbits.

The derivative of this cubic is 1+X+Y+Z+XY+XZ+YZ, with X=x,Y=x^(2^a),Z=x^(2^b). Normal-basis Frobenius orbit packing preserves equal-output witnesses and identifies translation pairs by x~x+1. Reciprocal torsion gives the first exclusions; remaining cases use ground and trace-one orbit packing, norm-pair and relative trace affine systems. The four degree54 residuals were solved in GF(2^18), the four degree56 residuals in GF(256). The final degree58 residual (a,b)=(15,45) was solved by fixing the derivative trace to 1 and solving an affine binary linear system in each trace coset: 368202 trace trials, 80654 soluble systems, 368921 enumerated points. Three translated-pair representatives give six inputs. The selected direct/inverse certificates are in Sample.lean.

Independent carryless polynomial replay verifies all 1806 direct/inverse rotation certificates in three independently tested irreducible field models, 21672 original/rotated derivative evaluations and 12642 separation inverses. 170084736 heterogeneous completed search iterations (failed bounded searches are never used as proof). The ground run was interrupted and resumed for missing rows; an erroneous no-argument subfield invocation produced no rows and is excluded. Full executable archive and all 1806 Lean candidates local. Four representative Lean candidates staged remotely; all are uncompiled. Existing priority jobs take precedence.

## Exact subfield transfer

For even r dividing n, the unique subfield GF(2^r) is preserved by x^d. Its derivative fibres are subsets of the ambient derivative fibres, so differential uniformity cannot increase on restriction. A unit modulo 2^n-1 reduces to a unit modulo 2^r-1. For the normalized odd shifts above, if a,b are distinct modulo r the restriction has binary weight three; if they coincide it is the Gold exponent 1+2^((a+1) mod r). The latter derivative is 1+x+x^(2^(a+1)); the kernel of its linear part has size 2^gcd(a+1,r), including the linear case gcd=r. Thus if the ambient cubic is four-uniform, for each r in {32,40,48,56} dividing n, the completed restricted no-survivor census forces a=b mod r and gcd(a+1,r)=2. Equivalently for the lcm L of those divisors (if nonempty), a=b mod L and gcd(a+1,L)=2. If L=n, the first condition contradicts 0<a<b<n. Therefore no weight-three unit is four-uniform in any of the LCM closure degrees 32,40,48,56,96,160,224,240,280,336,480,672,1120,1680,3360. This is an ordinary consequence of the physical censuses, not an unrestricted H4 bound or a fresh kernel result. No claim of novelty outside this research corpus.

Archive cubic-ambient-545658-20261208.zip SHA256 90fe016d6214097a9ffdd993c0ee5496e7d033b3f27eabee8f967bf35dac14a7. Certificate JSON SHA256 60ef631fd692cabdee16ffeca192a7e0528172efa8311625f2a0a81ade8e5986. Full Lean SHA256 cd32852b5a2e32902ddc1049301e045801d333f40443ee54d98c3eeb66266481. Results SHA256 fe0187613389f0642ddcede2309cc55400cc22d530478f3138cf47eac5dcc327. No publication or credit claim.
