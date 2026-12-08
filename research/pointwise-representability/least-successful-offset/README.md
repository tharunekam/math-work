# Prescribing the exact least successful offset

**Formal result.** For every primitive T and every cutoff B, [SunLeastNormOffset.prescribed_least_offset](../../../lemmas/SunLeastNormOffset.lean) gives a represented n>B in the seven-mod-eight stratum with exact least offset T. Both proof modules passed the stock warning-as-error compiler and independent kernel replay. The [receipt](../../../verification/pointwise-representability/least-successful-offset.json) binds their source and dependency hashes. The general arbitrary-modulus formulation below is the paper extension.

A binary norm here is an integer of the form x²+y² with x,y natural. Let T be any primitive restricted offset, of one of the forms 9ᵇ+25ᵈ, 4·9ᵇ+25ᵈ, or 9ᵇ+4·25ᵈ. There are arbitrarily large represented n ≡ 7 (mod 8) such that n−T is a binary norm and **none of n−S for any integer 0 ≤ S < T is a binary norm**. The least successful restricted offset at every such n is exactly T. Thus every value in the primitive offset set occurs infinitely often as the exact least successful value.

## Construction

More generally, fix a positive modulus q, coordinate residues x₀,y₀ modulo q, a length L, and a lower bound B. There are arbitrarily large norms u=x²+y² with x ≡ x₀, y ≡ y₀ modulo q for which u+1,…,u+L all fail. Their failures may be certified by distinct primes exceeding B.

For each i from 1 to L choose a different prime pᵢ ≡ 3 (mod 4), greater than max(B,L,q). There are infinitely many such primes by the classical elementary argument using 4 times the product of any proposed finite list minus 1. Seek x²+y² ≡ pᵢ−i modulo pᵢ². The right side is a unit since pᵢ>i. In the field of pᵢ elements the set of squares and its translate subtracted from −i each have (pᵢ+1)/2 elements, so they intersect. Consequently there are a,b with a²+b² ≡ −i modulo pᵢ, and after swapping these coordinates if needed, a is a unit. Replacing a by a+pᵢh changes the norm by 2apᵢh modulo pᵢ². Choose h to obtain the desired residue.

The Chinese remainder theorem on each coordinate now combines the two base residues modulo q with these prescriptions modulo every pᵢ². Let P=q·∏pᵢ² and take any nonnegative solution x,y. For every k≥0, uₖ=(x+kP)²+y² is a norm in the required coordinate classes. Moreover uₖ+i ≡ pᵢ (mod pᵢ²) for each i. A prime congruent to 3 modulo 4 can divide a sum of two squares only if it divides both coordinates, which would make its square divide the norm. This excludes every uₖ+i. The sequence is strictly increasing.

For the opening theorem, take L=T, q=8 and n=uₖ+T. When T ≡ 2 modulo 8 choose x₀=1, y₀=2. When T ≡ 5 choose x₀=y₀=1. These are exactly the two residues of primitive T. Then n ≡ 7 modulo 8 and n−S=uₖ+(T−S) has the certified obstruction for every smaller nonnegative S.

## Replay

Run `python3 verify.py` and compare the output to `examples.json`. The two examples choose T=29=2²+5² and T=106=9²+5². Each example records x, y, P and the ordered list of obstructing primes. An independent check needs only the equalities (x²+y²+i) mod pᵢ² = pᵢ and P mod pᵢ² = 0, plus x,y modulo 8. The construction handles any T through the theorem. The two lists illustrate it and do not constitute a full formalization of the general theorem.

On these inputs an offset succeeds by construction. Settling H2 still requires an argument that applies to an independently prescribed input n.
