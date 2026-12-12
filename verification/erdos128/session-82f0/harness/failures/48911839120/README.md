# Compact leaf 3: authenticated Algebra failure

Run 48911839120, job 150428919297, activation 8351b45627688b6ba234787faa58383c88774b8b; frozen source 5383ed58c9d498187499d5e1bd072953aad89195.

The pinned environment was prepared successfully. QPrototype.Definitions and CompactSelection each passed strict Lean compilation and a fresh leanchecker replay. Compact.Algebra failed in quad_const: the rewrite retained an outer constructor while the goal used a constant matrix; strict lint also rejected two unused simp arguments. No later module, literal-type gate, or named-axiom gate ran. This is a failed support attempt, with no stock or full-domain acceptance.

The original artifact ZIP was independently authenticated against GitHub artifact 16588269619: 1,030,160 bytes, SHA256 26bcfaeff57ad2291f1aaa7d90ba606113f787baef737fc68f3dfa369b8e1069. Both current checksum indexes, every staged immutable source/data blob, the control/runtime/request bindings, completed gate commands and object hashes, and the failing command streams were checked. The 101 raw files are preserved byte for byte, including empty streams; compiled objects are indexed but not copied.

Exact diagnostic: raw/e128-verification/0022-compile-E128Session82f0.Compact.Algebra.stdout.
