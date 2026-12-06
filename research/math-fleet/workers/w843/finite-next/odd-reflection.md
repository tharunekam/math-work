# Reflection of parity-normalized residue covers

Let the interval be `1,…,L` with even `L`, and assign the even residue to 2. The remaining sites are precisely the positive odd integers below `L`. Reflection sends each of those sites `n` to `L−n`, and sends a residue `r mod p` met at such a site to `(L−r) mod p`. The reflected assignment still covers all even sites by 2. For the odd sites, the remainder identity follows immediately from `n = n % p + p*(n/p)` and `n ≤ L`.

Thus a blocked profile `(0,b,c)` for primes 2, 3 and 5 also rules out its partner `(0,(L−b) mod 3,(L−c) mod 5)`. When `L≥5`, CRT gives one fixed pair and seven two-element orbits. Each internal p-way certificate split permutes its children by the same permutation; at each leaf the reflected nonnegative integer weights have identical residue-class maxima. This preserves every strict dual margin.

The BigInt verifier accepted the reflected versions of all 45 archived profiles at cutoffs 101, 103 and 107, checking 13,297 weighted leaves. Reflecting twice reproduced every source tree exactly. The native Windows check independently reconstructs these files from Git, verifies the SHA-256 receipts and compiles the two general theorems with Lean 4.33.1. Its formal verdict is pending at this checkpoint.

Run `node make-dual-tree.mjs CUTOFF LENGTH --odd-reflection` for the optimized generator. Without the flag the original 15 direct searches run. Archives using reflection contain the eight lexicographically least representatives. The Python assembler expands all 15 and verifies the complete stored digest. Both integer checkers replay every expanded leaf. The Lean generator proves the eight retained trees and applies the general reflection theorem seven times.
