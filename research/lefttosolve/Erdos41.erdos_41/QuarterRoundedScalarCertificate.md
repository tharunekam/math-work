# Rounded power certificate for the 5/4 test

The scalar comparison can be performed with two fixed-point tables and a 121-bit sum. Set D = 2^48. Set P(0) = Q(0) = D, P(i+1) = floor(P(i) 511^32 / 512^32), and Q(i+1) = floor(Q(i) 511 / 512). The P table has 254 entries and the Q table has 32 entries.

For 0 ≤ x ≤ 8100, write x = 32j + k with 0 ≤ k < 32. Induction gives P(j)512^(32j) ≤ D511^(32j) and Q(k)512^k ≤ D511^k. Their product bounds the original ratio from below by P(j)Q(k)/D².

Replacing each of the two normalized powers in every QuarterGeometricScalar.term by this lower bound gives the integer numerator 1833988531723384512365997782663557440. The cross-multiplied target has left side 1104695295208503290635529726062089467085122583861756257831025239540417686543699237969169003165397291264000000 and right side 1097333190904152836892384755897524291248376697681853430634565655734335663633868261658263152100909060676648960; the integer part of one million times their ratio is 1006709. The target uses the strict inequality 4 low > 5 high from the existing scalar coefficient. All values were computed using integer arithmetic.

The file QuarterRoundedPowers.lean records the inductive certificate. Its pinned Lean check is pending at this checkpoint. The old scalar input and its comparisons remain available at QuarterGeometricScalar.lean.
