# Every ground-output derivative fibre in a binary quadratic extension

Let K have q elements and F have q². For a positive exponent d write D_d(x)=(x+1)^d+x^d. Define the binary polynomial P_d(T) by P_d(z²+z)=z^d+(z+1)^d, with P_0=0 and P_1=1. The recurrence P_{d+2}=P_{d+1}+T P_d follows from the polynomial X²+X+T. Let S be the absolute-trace-one subset of K. The formula below gives the complete fibre size over each y in K without enumerating q² inputs.

1. Count the ordinary ground inputs x in K satisfying D_d(x)=y.
2. For each t in S with P_d(t)=y, add 2. These are the two relative-trace-one inputs z,z+1 with z²+z=t.
3. For every unordered pair of distinct t,s in S with P_d(t)=P_d(s)=w and each of the two v in K satisfying v²+v=t+s, set B=tP_{d-1}(t)+sP_{d-1}(s). Add 4 at the single ground output y=(w v+B)/v^d. When the two values agree, add 4 for each separately.

All additions count physical inputs, and the three classes are disjoint.

## Proof

For a nonground input x, put b=x+x^q in K^*, z=x/b, and z'=z+1/b. Then z^q=z+1, and z' also has relative trace one. Write t=z²+z, s=z'²+z' and v=1/b. Thus t,s belong to S and t+s=v²+v. The relative trace of D_d(x) is b^d(P_d(t)+P_d(s)). This is zero exactly when P_d(t)=P_d(s). As x runs over relative trace one (b=1), z'=z+1 and P_d(t) is the output. There are exactly two z for each trace-one t.

For b≠1 the parameter t differs from s. The identity z^d=P_d(t)z+tP_{d−1}(t) follows by reduction modulo z²+z+t and holds for d=1 as well. Under the common-trace condition, z^d+z'^d=w v+B. Multiplication by b^d gives the stated output. Conversely, fix an unordered pair {t,s} and a root v. Both v and v+1 lie in K^* and are nonunity because t≠s. Choosing one of the two z above either t or s produces exactly four distinct x=z/v with the same output. Their full set is {x,x+1,x^q,x^q+1}. The recovered data b, {t,s}, v are intrinsic to that set. Every nonground physical input is thereby counted once.

## Application to three finite censuses

Using all unordered equal-P_d edges for each candidate that survives the positive-orbit and subfield sieves gives the following complete finite distribution. The 54 negative reciprocal classes in degree 30 and the 8 in degree 28 that have at most four inputs at every ground output all have a Frobenius torus restriction. In degree 26 the complete exception list to that implication consists of the three rows in the table. Every listed class still has an explicit six-input nonground fibre.

| Ambient degree | Negative reciprocal representatives checked | A ground output has at least six inputs | Every ground output has at most four inputs | Torus representative counts in the latter set |
|---:|---:|---:|---:|---|
| 26 | 39,573 | 39,396 | 177 | 1 (174), 5 (2), 65 (1) |
| 28 | 20,384 | 20,376 | 8 | 1 (8) |
| 30 | 27,217 | 27,163 | 54 | 1 (54) |

| d in degree 26 | Minimum doubling residue mod 8191 | Minimum doubling residue mod 8193 |
|---:|---:|---:|
| 4129 | 67 | 65 |
| 8203 | 3 | 5 |
| 16381 | 4095 | 5 |

The repository packets `degree26-census/exact-words`, `degree28-census` and `degree30-census` contain the complete exponents, original-field six-input fibres, exact field definitions, standalone generation and independent arithmetic verifiers. The companion JSON lists every excluded reciprocal index whose six-input witness must have nonground output for this orientation. Both doubling and inversion preserve the property for permutations. More precisely, if de≡1 mod q²−1 and y≠0, the bijection z=x^d/y takes the d-fibre at y to the e-fibre at y^(−e). Indeed z+1=(x+1)^d/y, so the inverse-power derivative is 1/y^e. The output transformation permutes K^*. The zero fibre is empty for a permutation. Thus the ground-output bound proved on each representative holds throughout its full reciprocal class.

The degree-26, 28 and 30 original witness packets are pinned respectively at `27350023b74dcc7ad5176f51ac50f2639e4bef86`, `b8d09bce8f918827485432174bf451a0e3f9cd72` and `44692cd9df9eaa1142f7a00601311fdad1ef4491`.
