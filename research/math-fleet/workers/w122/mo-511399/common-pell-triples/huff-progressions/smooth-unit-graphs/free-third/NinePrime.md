# Nine-prime destination obstruction

For any positive integral coefficient triple with six distinct positive inputs, and for every chosen pair a<b of its coefficients, at least one rational number among

    a(1+bx)/(b−a),       b(1+ax)/(b−a)

over the six inputs has a prime factor at least29 in its reduced numerator or denominator. All possible positive integral values of the third coefficient are covered.

The method and the effective general fixed-prime-set result are proved in [EveryThirdCoefficient.md](EveryThirdCoefficient.md). The existing bounded-memory code regenerates all8,828 primitive ABC triples for the first nine primes, as counted by von Känel–Matschke. Thus the input list is exhaustive at every exponent. There are1,454 scaled first-pair blocks with at least six possible heights. The exact residue search visits1,886,128 partial choices, prunes1,752,156 and returns32,297 six-subsets.

A deterministic cover consists of847 three-equation norm systems. All847 complete under the original arbitrary-multiplier Matveev exponent bound, with21,064,771 actual residue tests. The final exact six-condition lift gives

| Remaining third-coefficient possibilities | Six-subsets |
|---|---:|
| Lower chosen coefficient only | 20,736 |
| Upper chosen coefficient only | 11,429 |
| Empty positive set | 132 |

Every nonempty case contradicts distinctness of the three coefficients. The native Python lift independently checked the covering and every original square condition. The complete triple inputs, exponent moduli, analytic cutoffs, surviving indices and exact integer solutions are preserved in `large-prime-certificate.json`, together with the previous eight-prime data. Run `python3 replay-large.py` to regenerate and verify both full proofs. A worker process handles one norm triple at a time.

The original unrestricted six-input problem remains open. This theorem constrains the destination coordinates for every possible coefficient pair.