# The exact chromatic index of the support-twelve completions

All 8,931 configurations in the Erdős 19 support-twelve census have chromatic index **12**. The same equality holds for every one of the 338,731 eleven-triple geometries in the broader census on twelve occupied vertices. The parent computational enumeration and its precise hypotheses are in the adjacent `support-twelve-census` directory.

Let `h` be the thirteenth point, which belongs to no large line. Each of the twelve pairs joining `h` to another point is a line. All intersect at `h` and must receive distinct colors. The original Lean 4.33.1 kernel checked this lower bound in `TwelveColorLower.lean`, with the `CyclicColoring.lean` definitions from the adjacent census. Its original axiom audit is in `twelve-lower.log`.

For the upper bound, preassign color `i` to the pair joining `h` to vertex `i`. This fixes the names of all colors. The search then colors the remaining lines, selecting one with the greatest number of forbidden colors and breaking ties by its remaining degree and a seeded priority. Each returned assignment is verified independently by reconstructing the uncovered pairs and accumulating the occupied vertices of every color class. Twenty deterministic restarts of up to 500 search nodes were allowed. All 8,931 targets finished by the second attempt. All 338,731 eleven-triple geometries finished by the third attempt.

| Census | Geometries | Lines checked | SHA-256 of the verified color bytes |
|---|---:|---:|---|
| Registered target hypotheses | 8,931 | 496,692 | `96ce3ef1f39aefb9e515119e99ed428b30133638b86c983fa87b6965632f8653` |
| All eleven-triple geometries | 338,731 | 18,968,936 | `593a54c47efd93541aecb473c6302f0a66335fcdfd0e6f494cfdf86e91c50ce9` |

Run `python3 verify-twelve.py certificates` to replay the target arrays. Each JSONL row contains its list of large-line bitmasks and the twelve-color assignment in hexadecimal digits for all completed lines sorted by increasing bitmask. For the broader replay, generate `rank11-run/families-11` as described in the adjacent census. Compile `twelve-color.cpp` with a C++20 compiler, run it with arguments `20 500` on that file as standard input, and pass the input and resulting output filenames to `verify-twelve.py`.

The global classification of admissible incidence families relies on the exhaustive canonical enumeration documented in [research PR #648](https://github.com/tharunekam/math-work/pull/648). The lower bound is a kernel theorem. The upper bounds in this packet are independently replayed constructive certificates for all the enumerated configurations.
