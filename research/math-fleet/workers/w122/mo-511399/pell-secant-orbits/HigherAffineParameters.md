# All positive coefficient parameters on 1,798 affine pencils

The coefficient range is unrestricted. Among the 1,798 integral fixed-height pencils of HigherAffineInputs.md with 2≤u≤1200, exactly 272 have positive coefficients giving all three prescribed inputs. Each of the 272 has infinitely many positive models. The other 1,526 have none. The earlier bounded search found 30 of these pencils before b exceeded 10^200; 242 additional pencils first appear beyond that bound.

Here v=1 or 2, m is positive, mv divides 2, u and v are relatively prime, h=mv(u+v)/2 is integral, and the linear coefficient equation (u−v)b−(u+v)a=2/(mv) is integrally soluble. The heights are M=mv²,h,R=mu² with c=a+b+abR. Each admissible solution of the fixed-input square condition gives

    Z²−D V²=k²,     k=2u+v,     2v(u+v)=D s²,     Z=K b−v,
    K=muv(u+v),     s divides V,

where D is squarefree. The other necessary and sufficient congruence is (u−v)b≡2/(mv) mod (u+v). Thus b must lie in one residue b₀ modulo B=(u+v)/gcd(u−v,u+v), and the complete restrictions on (Z,V) are

    Z≡K b₀−v mod (K B),   V≡0 mod s.

All positive solutions have Z>0; choose V≥0. Recover b and a from the formulas above. When D=1, factor (Z−V)(Z+V)=k² with both factors positive. All 39 split pencils give no positive admissible model. In particular Z≤(k²+1)/2, so the direct bounded routine used by the generator covers every split case. The independent checker directly enumerates the divisors of k² without invoking that routine.

## Reducing all nonsplit solutions to finite seeds

For D>1 take the least positive unit ε=P+Q√D>1 with P,Q positive integers and P²−DQ²=1, computed by ordinary continued fractions. Multiplication by ε and its inverse preserves the integral coordinates. Every solution with Z>0,V≥0 has a unique seed satisfying k≤Z+V√D<kε. Hence k≤Z<kP, V≥0. The zero seed (k,0) is included.

For V>0 write g=gcd(Z,V), h₀=k/g, Z'=Z/g, V'=V/g. Then g divides k and gcd(V',h₀)=1. Put N=h₀² and write Z'≡rV' mod N, where r²≡D mod N. The fraction (Z'−rV')/(NV') reduces to a fraction with denominator V' after the division in its numerator. Its distance to (√D−r)/N is 1/[V'(Z'+V'√D)]<1/(2V'²), hence it is a regular continued-fraction convergent. Enumerate all g dividing k, all modular roots and all convergents up to the seed bound, checking both the original norm and k≤Z<kP. This gives exactly 23,017 seeds across the 1,759 nonsplit pencils. Each seed covers its full forward ε-orbit.

## Local restrictions and index reconstruction

On each seed write Z_j+V_j√D=(Z₀+V₀√D)ε^j, j≥0. At each prime power in KB and s enumerate the exponent residues giving the required two congruences. Beginning modulo p, lift each surviving exponent from p^e to p^(e+1) over the ratio of the successive unit orders. Combine the local exponent congruences by the generalized Chinese remainder theorem, retaining all compatible residues. If any remain they lift to infinitely many nonnegative exponents. The powers tend to infinity and eventually give a,b>0. Failure on every seed excludes all positive coefficient specializations on that pencil.

There are 903 admissible seed orbits and 2,093,160 compatible exponent classes. The stored result lists the seed, unit, common local period, number of classes, and first representative per admissible orbit. The programs regenerate the full sets. The period is the least common multiple of the tested full-unit orders; a residue set may itself have a shorter period. Across the nonsplit pencils, 1,487 have no admissible seed and 272 have at least one.

The generator factors modular square roots and uses quadratic-ring multiplication. The checker independently enumerates every residue mod h₀ and its lifts mod h₀² to reconstruct the congruence roots. For each prime power, it computes matrix orders by stripping prime factors from a proven multiple. At the first level one can use |SL₂(F_p)|=p(p²−1); at each higher level a returning matrix modulo p^e has p-th power returning modulo p^(e+1). Exact modular matrix powers check the computed order. The checker also changes the order of the local congruences and combines them recursively, comparing the number of classes, minimum exponent, and period on every orbit. Both paths use the continued-fraction completeness argument for the seed bound.

    node higher-affine-parameters.mjs
    node higher-affine-parameters-verify.mjs
    node higher-affine-compressed.mjs

## A finite input search on coefficients beyond 10^200

For each admissible orbit take its first reported exponent j₀ and exponents j₀+L, j₀+2L, j₀+3L, with L the full local period. Keep only b>10^200. A clipped positive quadratic-ring product tests this bound exactly, without expanding very large powers. It retains 3,546 distinct models. At each search prime p compute Z_j modulo K(u+v)p before dividing to reconstruct b modulo (u+v)p and a modulo p. Thus all three coefficients are known modulo p even if p divides one of the coefficient denominators.

The checker tests every positive x≤1,048,576 on every selected model. For a nonsquare residue at any prime the original product cannot be a square. All 3,718,250,496 model/input pairs were covered; exactly 9,870 prescribed inputs lie within this interval. Every other pair failed a square test at one of the search primes. No unverified residue survivor remains. The four exponent choices and finite cap describe this last search; the coefficient classification above includes all exponents without a cap.
