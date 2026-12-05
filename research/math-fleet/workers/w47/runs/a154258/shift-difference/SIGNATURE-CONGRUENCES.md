# Congruence classification of the least signature-specific gaps

The least genuinely missing distance from each ordered pair of admissible Fibonacci signatures is in SIGNATURE-GAPS.md. Eight of the nine gaps have representatives modulo every positive modulus. For each modulus these representatives occur as arbitrarily large positive differences with precisely the same ordered signatures. The remaining entry, 4 for (even,odd) at both endpoints, already fails modulo 8. The same all-moduli statement holds for both parity-aggregated missing distances 46 and 48.

## Signed Fibonacci witnesses

The integer-indexed extension satisfies \(F_{-r}=(-1)^{r+1}F_r\) for \(r>0\). Every row below gives an exact identity \(F_s+F_t^2+d=F_b+F_u^2\) in this extension. The Fibonacci parities agree with the indicated row and column. Indices of either sign and indices 0 and 1 are used solely for the auxiliary identity.

| Smaller signature | Larger signature | Missing distance | Signed indices \((s,t;b,u)\) |
| --- | --- | ---: | --- |
| Odd, odd | Odd, odd | 48 | \((-4,1;8,5)\) |
| Odd, odd | Odd, even | 17 | \((-2,1;-7,3)\) |
| Odd, odd | Even, odd | 35 | \((-4,1;6,5)\) |
| Odd, even | Odd, odd | 27 | \((-1,0;4,5)\) |
| Odd, even | Odd, even | 14 | \((-2,0;-7,0)\) |
| Odd, even | Even, odd | 14 | \((-4,0;-3,4)\) |
| Even, odd | Odd, odd | 33 | \((-6,1;-1,5)\) |
| Even, odd | Odd, even | 12 | \((-6,1;-1,3)\) |
| Either odd-sum signature | Either odd-sum signature | 46 | \((-6,5;-2,6)\) |

For a modulus \(m>0\) use the Fibonacci period modulo \(2m\). The pair transition \((a,b)\mapsto(b,a+b)\) is a bijection on pairs of residues, with inverse \((a,b)\mapsto(b-a,a)\). The period therefore works on both positive and negative integer indices. Translate each of the four signed indices independently by sufficiently large nonnegative multiples of the period to obtain allowed indices at least two. All four Fibonacci residues are preserved modulo \(2m\), simultaneously preserving each parity and the original oriented difference modulo \(m\). Finally increase the upper squared index by further periods until the positive difference exceeds any chosen bound. This constructs unbounded actual differences congruent to the genuinely missing one for each modulus.

The excluded ninth entry admits a fixed modulus: the even values of the Fibonacci sequence are 0 or 2 modulo 8 and odd squares are 1 modulo 8. The resulting shifts are 1 or 3 modulo 8, so the residue 4 cannot occur in their differences. These two alternatives account for all nine signatures.
