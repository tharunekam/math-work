# Elimination of the exceptional joint prime 56,598,313

Consider the full-degree affine triangular-input construction with positive leading adjacent-difference value and nontrivial input cyclic denominator \(d^2\). If the output leading coefficient passes the rational-square condition, its cyclic denominator is \(e^2\). Then the largest prime dividing \(de\) must exceed \(Q=56{,}598{,}313\).

Suppose the joint maximum is \(Q\). The [mixed](mixed-small-grid.md) and [shared](shared-small-grid.md) supplier comparisons restrict its support to \(3,31,487,Q\). Each of \(31,487,Q\) occurs with exponent at most one in each of \(d,e\). The [three-primary inequality](three-grid-cycle-obstruction.md) gives \(2\max(v_3(d),v_3(e))\le2+5\), so each exponent of three is at most three. [Orders and exponents](exceptional-q.md)

Let \(L\) be the least common multiple of the orders modulo the two cyclic denominators, with order one for modulus one. Assume a supplier \(q\) occurs on at least one side.

| Supplier \(q\) | Shift \(H\) | Order \(h\) of \(10^H\bmod q^2\) | Denominator \(t\) of an extra linear shift |
|---:|---:|---:|---:|
| 31 | \(L/5\) | 5 | 1 |
| 487 | \(L/9\) | 9 | 3 |

For 31 the order modulo \(31^2\) is \(465=3\cdot5\cdot31\). The other orders divide a power of three, 486, or \(Q-1=2^3\cdot3\cdot31\cdot127\cdot599\). Thus \(v_5(L)=1\) and the shift fixes all components except \(31^2\).

For 487 the order modulo \(487^2\) is \(486=2\cdot3^5\). The other components have order with three-adic valuation at most four, including a possible \(3^6\) component. Thus \(v_3(L)=5\), \(v_3(H)=3\). This shift fixes \(31^2,Q^2,3^2,3^4\). Modulo \(3^6\), the formula \(v_3(10^H-1)=2+v_3(H)=5\) gives \(10^H=1+c3^5\bmod3^6\), with \(j\)-th power \(1+jc3^5\bmod3^6\). Thus a possible \(3^6\) component contributes a constant plus \(\ell j/3\) modulo one.

By CRT the fractional positions on each side have the form
\[
 y+\alpha g^j/q^2+\ell j/t\pmod1,\qquad 0\le j<h.
\]
Here \(\alpha=0\) if the supplier is absent on this side, and otherwise ranges over the units modulo \(q^2\). Allow every \(0\le\ell<t\) and all real translations \(y\). Use \(g=10^{\mathrm{ord}_{q^2}(10)/h}\bmod q^2\). The actual generator \(10^H\) is \(g^u\) with \(u\) coprime to \(h\). Reindex both sides by the same permutation \(j\mapsto uj\bmod h\) and adjust the two slopes by \(u^{-1}\bmod t\), valid since \(t\mid h\). Retain the first \(\min(h,8)\) labeled positions. An ordinary digit shift takes both sides to \((10\alpha\bmod q^2,10\ell\bmod t)\), a permutation.

Use the [exact ordered comparison](shared-small-grid.md). Put \(D=tq^2\) and \(r_j=(t\alpha g^j+\ell jq^2)\bmod D\). For quotient and remainder \(10^w r_j/D=b_j+v_j/D\), enumerate cuts \(z=0\) and \((-v_j)\bmod D\). At each cut, the prefixes are \(b_j+\mathbf1_{v_j+z\ge D}+C\bmod10^w\) for common integer translate \(C\). For \(w=3\), take all input translates before computing the two adjacent absolute differences in each padded word. For output \(w=2\), subtract the component at label zero modulo 100 to cancel the translate. Compare the full fixed-length ordered normalized vectors by their base-100 encoding. The translations may vary independently between ordinary positions. Thus every actual periodic pair must pass every comparison.

Normalize only the input to its ordinary-shift orbit representative and allow all output parameters. Skip only pairs in which the supplier is absent on both sides. Use batches of at most 63 input representatives in an unsigned 64-bit mask. Retain the particular input together with its output through all simultaneous ordinary shifts.

| \(q\) | Initial output-only / input-only / shared | After first position | Shared counts at each successive position |
|---:|:---|:---|:---|
| 31 | 930 / 2 / 1,860 | 0 / 0 / 3 | 2, 2, 1, 1, 1, 0 |
| 487 | 2,130,138 / 4,383 / 1,037,377,206 | 0 / 0 / 67 | 4, 1, 0 |

Therefore neither 31 nor 487 can divide \(de\). Only \(3,Q\) remain, and \(Q\mid d\) by the two-adic order comparison. All \(d=3^aQ\) have been excluded at this joint maximum. Combined with the exact exceptional-prime sieve and exclusions below \(Q\), this proves the strict bound. It is a joint bound for affine endpoints; it leaves the original infinitude problem and larger exceptional primes open. [Exclusion of \(3^aQ\)](three-grid-cycle-obstruction.md) · [Earlier lower bound](prime-order-descent.md)

Compile the [source](final_suppliers.cpp) with g++ -O3 -std=c++17 and run the binary separately with integer arguments 31 and 487. Both commands finished with status zero. [31 receipt](final-supplier-31.json) · [487 receipt](final-supplier-487.json)
