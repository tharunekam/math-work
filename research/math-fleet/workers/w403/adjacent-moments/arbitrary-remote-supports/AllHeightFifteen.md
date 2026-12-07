# Fifteen exceptional marks with no bound on their exponents

For every set \(T\) of 15 distinct positive exponents and every finite ordinary support \(S\) of odd cardinality at most \(13{,}333{,}335\), \(W_1(S)\ne W_3(T)\). There is no adjacency, minimum, maximum, or gap requirement. The [2,001 census](../leading-term/Cardinality2001.md) handles its lower orders. The [eleven/thirteen theorem](AllHeightElevenThirteen.md) and the common proof in [AllHeightSevenNine.md](AllHeightSevenNine.md) explain the full-order reciprocal expansion, exact bit branching, and outward-rounded real intervals.

The primary complete run tests 583,005 ordinary-order/dyadic-phase pairs in 106,675,745 binary-prefix nodes. At depth 60 it leaves 11 explicit prefixes. A new 280-bit exact Python continuation reconstructs their states from the root and excludes all 11 by depth 64, with no bound on the eventual highest mark. Its table records every original prefix and its actual final depth. The independent C++ replay changes the complement normalization, modular rows and mantissa arithmetic, visits 106,675,017 nodes, and leaves two prefixes at depth 62. Their masks equal two of the primary starting masks at orders \(6{,}005{,}753\) and \(8{,}459{,}317\). Any such continuation is included in the corresponding primary branch, which the exact continuation has already excluded.

## The mandatory distant mark

One added tail estimate makes the computation substantially shorter. Suppose \(r\ge1\) exceptional marks remain after a prefix of depth at most \(F\). The full ordinary monomial forces the sum of all exceptional exponents to be at least \((m-2)(m-1)/2-128\), a conservative form valid in either moment orientation for the tested orders. The prefix sum is at most \(nF\). Therefore at least one remaining mark is at least
\[
                  L=\frac{(m-2)(m-1)/2-nF-128}{r}.
\]
The scaled tail coefficient is below 16. The code explicitly checks that \(L\) exceeds its precision plus a fixed margin. The other \(r-1\) distinct marks at or after the next exponent \(e\) have reciprocal mass at most
\[
                2^{1-e}(1-2^{-(r-1)}).
\]
The distant mark's contribution fits in one further fixed-point unit. If \(U\) is an outward upper bound for the full earlier tail, the refined interval is \(U-\lfloor U/2^{r-1}\rfloor+1\). This estimate applies until all remaining slots are used, and preserves every possible unbounded continuation. The ordinary tail retains its original full reciprocal bound.

The original 93-bit scaled-factor recurrence uses depth 60. The independent normalized-factor recurrence uses depth 62, 93-bit mantissas and 94-bit complement factors. Its three-limb multiplication computes \(\lfloor xy/2^{94}\rfloor\) exactly. Write \(x=x_0+2^{32}x_1+2^{64}x_2\). Sum the three quotient parts and the carry from the remaining residues after division by \(2^{94}\). Each individual limb product has fewer than 128 bits for the enumerated viable phases, and the sum of residual parts is less than \(3\cdot2^{94}\). The complement expansion is truncated at ordinary reciprocal degree eight; \(2^{94}/(2003^8\cdot2002)<1\) bounds the discarded tail. All rounding allowances remain outward.

The continuation uses Python arbitrary-size integers with 280-bit mantissas, 21 ordinary scaled rows and exact moments modulo \(2^{181}\). Twenty-one distinct positive exponents already sum to more than 181, so the omitted modular derivative rows cannot affect any tested bit. The last ordinary scaled row is below one unit for the smallest residual order. The original broad \(4F\) error estimate is retained at \(F=180\); every branch actually closes by 64. The recorded zeros therefore prove the unrestricted-height conclusion.

At every listed residual, the exact center \(c=(n+2)!2^{-k-1}\) satisfies \(c(m-1)>m\) and \(c(n+2)<2(n+1)\). Thus any feasible factorial mantissa lies strictly between 1 and 2. This fixes its dyadic normalization uniquely when the continuation reconstructs the factorial at a higher precision. Both inequalities are checked by exact integers in the continuation source.

These calculations continue @kamijyojapan's registered question and @RoaringRagnar's moment representation, with the earlier order results of @jknollm and @YizhiJiao retained through the base census. The unbounded-ordinary-order root remains open.

[Primary source](verify_distant_tail_orders.cpp) · [Primary row](fifteen-primary.txt) · [Independent source](replay_distant_tail_orders.cpp) · [Independent row](fifteen-replay.txt) · [Exact continuation](complete_order_15.py) · [Complete final frontier results](order-15-continuation.json).