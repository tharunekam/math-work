# Independent review of normalized prime-power exclusion v1

**PASS for mathematics, source, exact dependency bytes, and the named statement guard. No compilation verdict is claimed.**

The source SHA256 is `2ece913aaa68d322b4989c943254e0e741a5d6951f6dddd248323088f13a7e59`; the guard is `b378f2ec2d86f8c5e53b18286926605aa92e3b5909374f336b04119b1132b5ed`. The complete source exactly equals the checked BoundaryCarry prefix, the unchanged height body with only its initial import line removed, and the new appendix. The private low-digit valuation declaration is byte-identical to the existing exact-valuation appendix.

The height theorem is used correctly with component variables (p^e,1). It is an arithmetic theorem without primality premises on those variables. Its ratio hypothesis is automatic, and normalization therefore forces p^e>4L². The exponent-zero case is excluded explicitly.

For positive exponent, c<p gives the domain of the exact prime-power block identity. The boundary correction vanishes: if p divides 2c+1, the quotient lies strictly between zero and two, forcing p=2c+1, so the incoming low-block carry quotient is zero. Otherwise the correction's factorization is zero. The two remaining low-digit valuations each cost at most one, so central-binomial payment is at most two.

The selected window term contains p^e. Full-window divisibility would force e to be at most that payment, hence e≤2. If p>2c, both low-digit valuations vanish, contradicting positive exponent and payment. Therefore p≤2c≤2L, yielding p^e≤p²≤4L² and contradicting height. This handles the intermediate primes above L without importing the false unrestricted square-size shortcut.

The named root-qualified guard is exact and retains all assumptions. The unmodified adapter's source/guard policies pass; assembled input SHA256 is `f0f42de05c42b0a2ad3a059b347340f987b0c5609be0c533bd4979987672cb80`. The height dependency is still awaiting actual run 46364736230; any repair must be reflected in a new complete-source binding. This complete source and its guard still require the pinned compiler and actual axiom audit.
