# Interpreting truncated cyclic distances

In a row [k,"signed-diameter",D,e,h], h is a certified lower bound for the signed distance of the negative translation with absolute exponent e. With a search cap L, the lower bound is min(e+2, m_L(e), L+1), where m_L(e) is the shortest mixed length found, or infinity if none is found. If h≤L the distance is exact. When h=L+1 the search establishes that the matrix is outside the radius-L ball. In either case h>D, excluding the proposed terminal split. The conclusion requires only the strict comparison with D.

The first encoding displayed min(e+2,m_L(e)) without truncating it at L+1. At 128 witnesses the displayed number exceeded the proven distance bound. Replacing those numbers with L+1 preserves all 128 strict exclusions and all case counts. The regenerated complete first bucket agrees with the corrected ledger.
