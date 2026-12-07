# The algebraic hybrid obstruction at absolute determinant three

No two primitive scalar affine families of coefficient determinant ±3, using prime rows p≤90 million, cover the full exponent plane even with a singleton at every one of finitely many odd prime moduli and a singleton modulo 4. The result complements the determinant 1, 2, 5 and 7 worker theorems. For the original unshifted odd-power exceptions the finite witness can, as before, be lifted to an exponent pair with no common odd prime.

Let the scalar forms be t=a k+b l and u=c k+d l. Their image is the index-three subgroup in which t is a unit multiple of u modulo 3. The checker can designate either scalar as the first one chosen. Choose a missing residue of u, then find a missing t in its required class modulo 3. For a specified t mod 3, every prime row has density at most 3/e if 3 divides its joint order e and at most 1/e otherwise.

The mod-3 algebraic exception can be assigned to **either** scalar. When u handles it, u avoids its specified value modulo 3. When t handles it, first choose u including its residue modulo 9, then vary t in its prescribed class. Adding 3 to t and holding u fixed changes the exponent vector (k,l) by ±(d,−c). These two entries are not both zero modulo 3, since the second form is primitive. Within the prescribed class of t, the forbidden original exponent point therefore excludes at most one of the next three residues modulo 9. Its additional cost is at most 3/2 for a row with 9 dividing e. When 9 does not divide e that restriction is independent of the row, conditionally on its prescribed class. The bound applies for any given u, so the forbidden subdigit can depend on u.

The other odd-prime exceptions and the mod-4 exception are allocated to either scalar as in `two-rank-plane-hybrid.md`; their moduli are coprime to 3. All remaining odd coordinates beyond each cutoff are assigned together. Scalar weights are rounded upwards. Locally admissible direction pairs agree in the projective line modulo 3, differ modulo 9, and differ at every other projected residue prime.

| Stage | Direction pairs checked | Pairs requiring another refinement |
| --- | ---: | ---: |
| Moduli 8, 9, 5, 7 | 1,935,360 | 8,064 |
| Add 11 | 1,064,448 | 616 |
| Add 13 | 112,112 | 0 |

The last two rows check only the refinements of the preceding unresolved pairs. They are disjoint from the pairs conclusively handled before refinement. Rather than traversing every 1,161,216-direction score at the final stage, the verifier reconstructs every relevant direction directly from its compatible prime-order projection bins. All score inequalities are checked in exact integer arithmetic.

```bash
node two_rank_determinant_three.mjs
```
