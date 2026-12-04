# A trace-one necessary condition for four-uniform power permutations in a quadratic binary extension

This note concerns the exact power-permutation orbit count in statements/oeis-a401119.lean. The derivation holds in every quadratic binary extension of the form given below. The pilot is finite evidence at dimension 32. It does not classify all slopes at dimension 32 or prove the conjecture for all even dimensions.

## Reduction and slope parameter

Let q=2^m, K=GF(q), L=GF(q^2), A=q-1, B=q+1, M=q^2-1, and let U be the norm-one subgroup of L*. A nonzero-input power permutation is specified by a unit d modulo M; take d positive, and define F_d(0)=0. For nonzero a, substitution x=ay takes D_a F_d(x)=b to D_1 F_d(y)=b/a^d. A six-point collision at increment 1 therefore excludes differential uniformity 4.

Suppose that the restriction of F_d to K belongs to the Frobenius orbit of inversion. Multiplying d by a power of 2 is postcomposition by Frobenius, so it preserves differential uniformity and leaves the counted orbit unchanged. Normalize d congruent to -1 modulo A and write d=t A-1. Introduce s=2t+1 modulo B. As A=-2 modulo B, one has d=-s modulo B; the permutation condition is exactly gcd(s,B)=1. Every admissible slope determines a unique normalized exponent modulo M by the Chinese remainder theorem. Multiplication of d by q (the remaining Frobenius shift preserving this normalization when the restriction orbit has full size m) changes s to -s. Function inversion exchanges the axes of the difference distribution, so it too preserves the maximum multiplicity: if F_d(x+a)+F_d(x)=b, then set y=F_d(x); F_d^{-1}(y+b)+F_d^{-1}(y)=a. Inverting the exponent changes s to 1/s. Thus one valid exclusion certifies all four slopes s,-s,1/s,-1/s, with duplicate slopes removed. The original count uses Frobenius orbits only; inversion is a rejection shortcut and does not identify counted positive orbits.

In the n=32 experiment m=16, B=65537 is prime. The full GF(2^16) census leaves only the ordinary inverse orbit (16 exponents); for all 32,752 other individual unit residues the supplied independent replay checks six colliding inputs. K embeds in the quadratic extension. Thus every exponent from a rejected residue has the same six-input collision in L. Of 2^31 units modulo M, 1,048,576 remain, forming 32,768 Frobenius orbits. The involution group on the B-1 normalized slopes has two size-two classes: {1,-1} and {256,-256}; all other classes have size four. Exactly 16,384 nonstandard classes remain after removing the ordinary inverse control. See full32-inventory.cjs, full32-inventory.json, full32-restriction16.json, full32-slopes.tsv. The inventory computes both Frobenius orbit minima in a four-slope class, or the unique minimum if compositionally self-inverse up to Frobenius.

## Trace-one slice and the Dickson product

Take x in L with relative trace x+x^q=1. Then x is outside K, hence neither 0 nor 1. Write z=(x+1)/x=x^(q-1) in U minus {1}. Conversely z in U minus {1} gives x=1/(z+1): z^q=z^(-1) implies x^q=x+1. The involution z -> z^(-1) interchanges x and x+1. Write z=w^2, uniquely because |U|=q+1 is odd. At the normalized exponent d=t(q-1)-1,

    F_d(x)   = (z+1) z^t
    F_d(x+1) = (z+1) z^(-t-1)
    D_1 F_d(x) = (z+1) (z^t + z^(-t-1))
               = (w+w^(-1)) (w^s+w^(-s)).

In particular every output on this slice lies in K*. To see it is nonzero, w+w^(-1) can vanish only at w=1 in characteristic 2, and w^s+w^(-s) can vanish only at w^(2s)=1; gcd(2s,q+1)=1 then again forces w=1.

Set h=w+w^(-1). The two roots of T^2+hT+1 are w and w^(-1). For w in U minus {1} they are distinct and not in K: K* and U intersect only at 1. After substituting T=h v the root equation becomes v^2+v=1/h^2. In a binary field this is nonsplit exactly when the absolute trace of 1/h^2, equivalently of 1/h, is 1. Conversely, nonsplit roots are swapped by x -> x^q and have product 1, so they do belong to U. This proves that the q/2 input pairs on the slice are in bijection with

    H = { h in K* : absolute_trace_K(1/h)=1 }.

Writing D_s for the binary Dickson polynomial characterized by D_s(w+w^(-1))=w^s+w^(-s), the output map on input pairs is h -> b_s(h)=h D_s(h). D_0=0, D_1=h, and D_(i+1)=h D_i+D_(i-1). Evaluating in U avoids constructing a degree-s polynomial. For either standard slope s=1 or s=-1, b_s(h)=h^2, which is injective; also 1 does not lie in H when m is even.

## Base-field pairs, including the exceptional output

On K the normalized map is the inverse permutation, with F_d(0)=0. At x outside {0,1}, the difference is 1/[x(x+1)], so for b nonzero the equation is X^2+X=1/b. Whenever soluble it gives exactly one unordered pair {x,x+1}. For b=0 there are no pairs because inversion is a permutation. For b=1 the boundary adds the pair {0,1}, whose difference is also 1; it does not arise from the rational formula. With m even, absolute_trace(1)=0, and the two nontrivial cube roots of unity form a second pair at b=1. Thus, for m even, the number Kpairs(b) is 0 at 0, 2 at 1, and 1 or 0 at other nonzero b according as absolute_trace(1/b) is 0 or 1. For m odd the boundary still supplies one pair at b=1, but the cube-root pair is absent.

The base-field and relative-trace-one inputs are disjoint. A necessary condition for differential uniformity at most four is therefore

    Kpairs(b) + #{ h in H : b_s(h)=b } <= 2  for every b in K.

A violation gives three distinct unordered pairs and hence six distinct inputs in the full field. Explicitly, lift any such h by taking either root of W^2+hW+1 and then x=1/(W^2+1). Replacing W by its other root swaps x with x+1. Add the base pair(s) solving X^2+X=1/b, and the boundary pair if required. If b=1 a single trace-one pair suffices when m is even; when Kpairs=1 two trace-one pairs suffice; when Kpairs=0 three trace-one pairs suffice. Conversely, the absence of a violation in this slice does not control other relative traces in L and is not a certificate of differential uniformity 4.

## Reproducible pilot

The 128 slopes consist of the ordinary-inverse control and 127 of the 16,384 nonstandard slope classes. The nonstandard schedule forces slopes 2, 3 and 256, adds 124 fixed midpoint quantiles in the full sorted inventory, and fills any difference from the front. This is a deterministic stratified pilot, not a random statistical sample.

The base field uses the primitive polynomial 65581 (x^16+x^5+x^3+x^2+1) and generator 2. The extension is K[u]/(u^2+u+2048), with 2048 the first polynomial-basis element of absolute trace 1. The packed element a+(b u) is a+(b << 16) as an integer; field addition is XOR. The norm-one generator is packed 396498851 and its cycle has exactly 65537 elements. Generation enumerates one representative j=1..32768 of each inverse pair of circle exponents; the lift and H membership are explicitly checked throughout setup.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic full32-slice.cpp -o full32-slice
    python3 full32-measure.py pilot 128 0 100 full32-pilot
    timeout --signal=KILL 120s python3 full32-verify.py full32-slopes.tsv full32-pilot.tsv full32-pilot-replay.json

The C++ scan used 0.0438 wall seconds and 6,112 KiB peak resident memory, with a 120-second hard timeout and 256 MiB address-space limit. Each of the 127 nonstandard slopes had a verified six-input collision. Every pilot collision was one base pair plus two relative-trace-one pairs; the first collision occurred after 7 to 1,295 slice pairs (median 531). The inverse control exhausted all 32,768 pairs without a collision. The pilot considered 101,524 slice pairs in total. A separate Python implementation uses carryless products followed by long polynomial division, schoolbook four-term quadratic multiplication and left-to-right full powering. It confirmed all 762 witness powers, three genuinely distinct pairs, slice membership, base-output classification, the field polynomial and pinned schedule. Its arithmetic does not use the C++ torus/log lookup tables for witness replay. The measured report records all unresolved and unprocessed scheduled indices explicitly. No evidence for the remaining 16,257 nonstandard classes is contained in this pilot.

For one concrete row, s=2 corresponds to normalized exponent 2147516414. The three even-representative pairs start at 49416, 93292 and 106732 and share output 27406; XOR 1 gives the partner in each pair. The first lies in K, the latter two have relative trace one. Their location and failure are independently reproducible from the packed integers and field polynomial.

The remaining step for this finite n would be to scan all nonstandard slopes under this same necessary test, retain and independently validate every explicit witness, and separately report any survivors. Even complete finite negative coverage would not prove the universal conjecture or provide a kernel-checked upper bound.
