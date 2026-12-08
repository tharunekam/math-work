# Sierpiński’s 25 masks through 10¹⁷

The 25 canonical residue masks admit 136,897 indices `k` for which `p = 278460k + 1 ≤ 10¹⁷`, including `k = 0`. Of these, 123,073 are above 10¹⁶. These counts include composite values of `p`. Each retained index satisfies all 25 bit tests from the parent reduction. Primality and the other hypotheses in the registered statement require separate work.

The independent enumeration starts with the six masks of smallest allowed proportion and constructs their complete wheel, of modulus 1,511,115,847. Its 1,777,440 allowed classes are ordered. Seven separate periodic tables cover the remaining 19 masks. Walking the wheel through the interval visits each candidate once, in order. A final arbitrary-precision calculation checks every returned index directly against all the original decimal masks.

| Limit on p | With the unit | Positive k | SHA-256 of indices with the unit |
|---:|---:|---:|---|
| 10¹⁵ | 1,391 | 1,390 | `b487648037426a9b4255bd473b45a3656851f4dfa1b0bb50120c4d8efd35ea65` |
| 10¹⁶ | 13,824 | 13,823 | `98f24600a62df09650287ac7324effd302ad00e145f32209979ee4ea97d2db5f` |
| 10¹⁷ | 136,897 | 136,896 | `ab16bd55c0f7ffd1cc06eaf61ee43c1290c28ec524ddb924c4780ebf1b074b77` |

The index hash uses increasing decimal integers, one per LF-terminated line. The full sequence has 1,737,114 bytes. The JSON receipt also gives hashes of the corresponding denominators, and hashes over the three separate bands.

To run the check, pass the original R2 Lean source file as the argument to `node enumerate.mjs`. The program requires its SHA-256 to be `fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544`. [Canonical parent blob](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/2150a04f5e8de94335121fa6b1e97b2f2e2515d3)
