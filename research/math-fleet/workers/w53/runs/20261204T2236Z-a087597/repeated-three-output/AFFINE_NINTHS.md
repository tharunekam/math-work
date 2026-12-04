# Triangular outputs of genuinely denominator-nine affine indices eventually have no decimal preimage

Fix a positive integer u not divisible by three, and an integer v with 9|(u+v). For every sufficiently large k the natural number

    Q_k=T((u·10^k+v)/9)

is not D(m) for any natural number m. This concerns unrestricted inputs m, including those with no specified functional dependence on k.

**Forbidden difference words.** In any consecutive portion of a decimal difference word, start with the possible current input digits {0,…,9}. Reading a difference e changes a set A to the set of digits y in {0,…,9} for which |x−y|=e for at least one x in A. The following three strings each produce the empty set. In the table a compact digit string denotes the set consisting of its listed digits.

| Difference substring | Successive possible current input digits |
|---|---|
| 839 | 0189, 3456, ∅ |
| 9135802469 | 09, 18, 45, 09, 18, 18, 36, 27, 18, ∅ |
| 876543209 | 0189, 1278, 1278, 2367, 2367, 034569, 12345678, 12345678, ∅ |

In particular these substrings can never occur anywhere in a nonzero value of D. Suppressing leading zero differences does not affect this necessary condition.

**The decimal periods.** Write X=10^k and γ=u²/162. Then Q_k/X²=γ+O(1/X), and the fractional part of 10γ is r/81 with r the residue of 5u² modulo 81. Since u² modulo nine belongs to {1,4,7}, the residue r modulo nine belongs to {5,2,8}. Multiplication by ten modulo 81 acts transitively on all nine residues in each of these three classes: 10^j r≡r+9jr modulo 81 and r is coprime to nine. This multiplication rotates the repeating decimal expansion of r/81. Taking the representatives 5,20,80 gives the following three cycles; ordinary long division verifies the displayed words.

| Representative | Repeated decimal block | Forbidden substring in the repeated cycle |
|---|---|---|
| 5/81 | 061728395 | 839 |
| 20/81 | 246913580 | 9135802469 |
| 80/81 | 987654320 | 876543209 |

Thus the significant decimal digits of γ eventually contain a forbidden substring in all cases. Normalizing γ to θ=γ/10^a in (1/10,1), for an integer a, only moves the decimal point. Choose a finite prefix of θ containing one full forbidden substring. If its length is N, then 10^N θ is not an integer, since γ has a nonterminating expansion. Consequently for all sufficiently large k,

    floor(10^N Q_k/(10^a X²)) = floor(10^N θ).

Since Q_k/(10^a X²) also lies in (1/10,1) eventually, that common integer specifies the actual first N significant digits of Q_k without any padding. Q_k therefore contains the same impossible substring. This proves the theorem.

For example u=1,v=−1 gives the repunit output indices (10^k−1)/9. Their triangular numbers eventually contain 839 and have no decimal-difference preimages.
