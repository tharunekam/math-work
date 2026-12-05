# Two exceptional characteristics have absolutely bounded normalized periods

Write \(T_p\) for the Fibonacci pair period modulo an odd prime \(p\), \(d_p=T_p/\gcd(T_p,6)\), and call a characteristic exceptional if \(d_p\) is divisible by \(4q\) for an odd prime \(q\), or by two different odd primes. Consider a finite full-progression cover in either input parity with **exactly two** exceptional primes \(p_1,p_2\). There is no bound on the number, periods or prime factors of the remaining characteristics. Then both \(d_{p_1},d_{p_2}\) divide the same explicit integer
\[
  D_*=2^{14}3^9 5^4 7^5 11^4 13^2 17^2 19^2 .
\]
Their gcd divides \(2^5 3^3 5^2 7\cdot11\cdot13\cdot17\cdot19\). In particular the two exceptional **characteristics themselves** lie in the fixed finite prime support of \(G_{6D_*}=\gcd(F_{6D_*},F_{6D_*+1}-1)\). An additional necessary condition is that they share at least one active coordinate, with the binary coordinate active only if \(4\mid d_p\). This yields a finite reduction of the two-exception problem. A proof ruling out every pair in this finite support is still open.

## Pairwise disjoint exceptional supports

For an exceptional prime \(p\), let \(S(p)\) contain the odd primes dividing \(d_p\); include 2 if \(4\mid d_p\). On any of the 32 admissible mod-six phase pairs, an exception without active binary coordinate leaves an escape in its own odd coordinates, for arbitrary choices of all unrelated digits. Indeed the single-exception argument at odd coordinates is uniform on every individual phase. The only remaining normalized orders with binary valuation at most one after its four-point intersection test are 15 and 30. For their three exact characteristics, the prior finite box audit gives maximum **zero** on every phase for every forbidden residue.

This proves simultaneous avoidance for arbitrarily many exceptional characteristics whose active supports \(S(p)\) are pairwise disjoint. At most one has an active binary coordinate. Handle it first using the unconditional one-exception theorem, or choose a dyadic survivor directly if none has an active binary coordinate. This selects a phase, the needed binary coordinates, and the odd coordinates of that first exception. Each remaining independent block has the phasewise escape just proved. Multiply the choices using CRT. Consequently every full cover, including one with many exceptional characteristics, contains at least two exceptional characteristics with a common active coordinate.

## Quantitative stability of the one-exception argument

On a fixed mod-six phase, the regular tower survivors factor as sets of pairs of \(q\)-adic coordinates, one per prime \(q\), with the binary lower bound averaged over the 16 eligible phases for a parity. The inequalities in AT-LEAST-TWO-EXCEPTIONAL.md also hold for arbitrary subsets of these coordinate spaces meeting its specified lower bounds, including the recorded individual odd-phase refinements. The proof uses no further internal description of the surviving sets.

The one-exception conclusion remains valid when **one** coordinate is arbitrarily trimmed: the maximum permitted loss, as an absolute fraction of that coordinate space, is \(1/k_q\) with the following integral denominators. For the binary coordinate one can lose that amount on every phase since the average then drops by at most the same amount.

| coordinate \(q\) | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(k_q\) | 265 | 668 | 40 | 3506 | 800 | 40 | 20 | 16 |

For \(q=2,3,5,7\), subtract the rounded-up loss from the certified lower numerator. The original inequalities \(s_2>1/8,\ s_3>1/9,\ s_5>2/25,\ s_7>4/49\) remain valid. The residual 69-order catalogue remains applicable with these thresholds: the direct one-coordinate exclusions at the next forbidden prime powers still hold. Recompute the four-point geometric test on the 69 orders and the complete projected-phase calculation on all 26 previously audited characteristics. The companion program verifies each of the four perturbations and the final absence of every permissible forbidden residue. Quinary and ternary finite-phase bonuses are preserved by an arbitrary absolute trimming of at most the displayed loss on each phase.

For \(q=11\), the earlier uniform scalar upper charge in the supplied receipt is 0.818757945 or less, rounded upward here for display. On its \(Q=121,\ T=242\) row, all three recorded unknown-factor slots paid the coarse value \(2/121\) rounded upward. Reprice all three with \(\min(2/Q,\max((864/Q^4)^{1/3},48/B))\), \(B=24200001\). The result satisfies \(s_{11}-1/800>2/11\), verified with exact integer rounding. For \(q=13,17,19\), the original \(s_q>0.18\) gives \(s_q-1/k_q>2/q\). A single exception involving one of these coordinates still leaves an escape there for every assignment of the other variables. If it does not involve the trimmed coordinate then any surviving value on that coordinate suffices.

## Private higher digits

Use ordinary coordinate orders \(q^u,q^v\) in the two exceptional characteristics after fixing the mod-six phase, with \(u\ge v\). For odd \(q\), these exponents are exactly \(v_q(d_{p_i})\). For \(q=2\), the ordinary coordinate exponent is \(\max(0,v_2(d_{p_i})-1)\).

Suppose \(q^{u-v}\ge 2k_q\). In each phase, partition the regular surviving \(q\)-coordinate pairs by their common lower residues modulo \(q^v\) in both indices. Discard the entire surviving part of any such fiber whose conditional surviving fraction is at most \(2/q^{u-v}\). The total loss is at most \(2/q^{u-v}\le1/k_q\). The robust one-exception theorem supplies a surviving assignment for the other coordinates and for the exception with exponent \(v\), using this trimmed regular set. The chosen lower \(q^v\) residue has surviving fraction strictly greater than \(2/q^{u-v}\) in its full high-digit fiber. Varying those higher digits keeps the smaller-order exceptional shift unchanged. For the larger-order exception, the ordinary Binet variable ranges over a coset of size \(q^{u-v}\) for each fixed squared index, and its forbidden value has at most two ordinary roots. Thus the entire high-digit hit fraction is at most \(2/q^{u-v}\), and some retained regular assignment avoids it. The supposed cover is impossible. This argument is valid in a finite common period even when the regular tower has higher digits beyond both exceptional exponents.

Hence \(q^{u-v}<2k_q\). Independently, when both exceptional characteristics touch a coordinate \(q\), choose its digits last. Their combined conditional hit fraction is at most \(2/q^u+2/q^v\le4/q^v\). If this is smaller than the certified surviving fraction, both constraints can be avoided there. For binary use a phase with dyadic survival at least its average; all regular odd towers survive on that phase. When just one exception uses an odd coordinate, first avoid the other exception and then vary this coordinate. Since \(s_q>0.18\) for \(q\ge11\), no odd \(q\ge23\) can occur in either exceptional order. At \(q\ge23\) the total cost is at most \(4/q<0.18\) if both use it, and at most \(2/q\) when only one does.

The bounds on the smaller ordinary exponent \(v\), the gap \(u-v\), and largest possible normalized exponent are as follows. The last column in the binary row includes the one restored binary digit of \(d\).

| \(q\) | smaller ordinary exponent | maximum gap | maximum normalized exponent |
|---:|---:|---:|---:|
| 2 | 4 | 9 | 14 |
| 3 | 3 | 6 | 9 |
| 5 | 2 | 2 | 4 |
| 7 | 1 | 4 | 5 |
| 11 | 1 | 3 | 4 |
| 13 | 1 | 1 | 2 |
| 17 | 1 | 1 | 2 |
| 19 | 1 | 1 | 2 |

All exponent bounds follow by comparing integer powers to rational thresholds; the companion program repeats every comparison. They bound the exceptional period even if residues for every permitted background characteristic are chosen adversarially.

## Replay

Run `node two-exception-finiteness.mjs at-least-two-exceptional.mjs at-least-two-exceptional.json exceptional-periods-refined.json coupled-ternary-towers.json doubled-prime-power-towers.json`. The checker draws the previously proved geometric and finite-grid predicates from the exact preceding verifier, supplies the smaller numerators, and compares all remaining boxes. The preceding verifier is immutable blob `c6ccbc3d2e1ae5d69f668a1b3ad7fab0afc878e2`; its complete receipt is `22431078ae12bdd7c370562f1140cba3807bf590`.
