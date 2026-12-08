# Complete 22+18 equality census

The 265,779 physical 22-site left halves have exactly 247 size-18 right completions on 132 distinct left halves. The remaining 265,647 left halves have no such completion. The complete parent 21-site catalogue generated each 22-site left mask by adding its largest site. The SHA-256 of its ascending positive-difference ULEB128 stream is `2215db7c30889ca9e60c10ce168537540aee12d7115293cd0190d4a8fc4c9c1e`.

The 65 disjoint ordinal ranges, all returned 40-site boards, the complete fibre multiplicity histogram and their aggregate work counts are in `all-22.json`. Its pair hash is `4152d040bc9c744f09d073fbede1f26b5a52ac4a1ce6d483361338f0dda0b625`, using 6-byte unsigned little-endian physical left followed by 6-byte unsigned little-endian physical right. Run `node run.mjs full 22` to repeat the entire finite calculation. A range can be replayed with `node run.mjs full 22 lo hi`. All files required by the computation were already pinned with the bounded and complete 23-site regression.

This enumeration is a native exhaustive computation. Its geometric constraints and per-board direct progression tests are independent of the separate site-by-site extension search. A formal Lean proof of the completeness of this census would require a certified enumerator.
