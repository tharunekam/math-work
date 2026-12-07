# Two-sided positive signed tests detect every B₃ collision

For any subset A of the nonnegative integers, the ordinary B₃ condition is equivalent to these two families of tests. For every m∈A, shift the suffix A∩[m,∞) by −m; for every M∈A, reflect the prefix A∩[0,M] about M, sending a to M−a. In each of these normalized rows require that every positive integer y have at most one representation y=b−c−d, up to exchanging c,d. Repetitions among low entries are allowed. There is no separate need to test B₂. This equivalence applies to finite rows and infinite rows, with every test involving actual integers.

The forward implication follows because affine reflection or translation preserves equality of three-sums, and positivity ensures the high b is distinct from both lows. Equality of two such signed representations therefore fixes b and the unordered pair of lows by B₃. Conversely the row shifted by its global minimum m contains zero. If two distinct old pairs had the same positive difference b−c, padding the low side with this zero would give two representations of the same positive label in the normalized row, with different highs. Thus the tests already imply B₂ (and empty rows are immediate). A nontrivial triple collision in a B₂ row cannot have a common site, since canceling it would leave equal ordinary two-sums.

Suppose sorted triples U=(u₁,u₂,u₃), V=(v₁,v₂,v₃) have equal total T and different multisets. Let m be their minimum and M their maximum. The two candidate positive scores are

    D₊=m+u₃+v₃−T,        D₋=T−M−u₁−v₁.

If D₊>0 then, in the m-normalized suffix, using each of u₃,v₃ as the high against the two smallest entries of the other triple gives two distinct signed representations of this score. Similarly if D₋>0 then in the M-reflected prefix the original minima act as distinct highs and give two signed representations of D₋.

If both m,M occur in U, then D₊=v₃−u₂ and D₋=u₂−v₁. Their maximum is at least half the diameter v₃−v₁. The only way both are nonpositive is v₁=v₂=v₃=u₂, which is already a common site; alternatively T equality would force the arithmetic progression u₁,u₂,u₃ in a B₂ row. The case with both extrema in V is identical. If m=u₁ and M=v₃, then D₊=M−u₂ and D₋=v₂−m. They are both nonnegative, and

    m+2u₂ ≤ m+u₂+u₃ = v₁+v₂+M ≤ 2v₂+M

implies M−m ≤2(D₊+D₋)≤4 max(D₊,D₋). Hence at least one positive witness is at least one quarter of the total diameter. The case with m,M on the reverse sides follows by symmetry. This exhausts all collisions and proves the equivalence.

Equivalently the integer ledger for two orientations must retain the complete high/low representation, with diagonal lows allowed. A budget of two anchors per positive label by itself does not distinguish two different diagonal witnesses. For example the Sidon row {0,1,4,6} has 4−2·0=6−2·1. This complement to ForwardGapIncidences.lean describes which normalized signed tests enforce the actual six-term lattice condition rather than only its counting bound.
