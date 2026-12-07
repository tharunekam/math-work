# Every compatible thirteen-site extension has a ten-site, six-distance subset

In every one of the 42,811 four-site extensions using at most seven lengths, three explicit deletions leave ten sites with six or fewer lengths. The zero-based slots of the old sites are 0 through 8. The four new sites occupy slots 9 through 12 in increasing profile order. A certificate triple consists of the colexicographic quartet index, a 13-bit site deletion mask with exactly three bits, and an allowed label mask with at most six bits. The 45 remaining unordered pairs were tested directly against that mask. The independent replay searches all 286 three-site deletion sets in increasing order of the number of old sites deleted. The result is sharp in all four cases.

| Old sites deleted | Compatible core and extension pairs |
| ---: | ---: |
| 0 | 41,066 |
| 1 | 1,316 |
| 2 | 382 |
| 3 | 47 |

Consequently a thirteen-site, seven-distance set with no ten-site six-distance subset cannot contain any of the 470 listed nine-site subpatterns. Unlike the earlier nine-site matching argument, this geometric conclusion makes no assumption on the colour graphs through the four new points. The source does assume that the nine-site subpattern is one of the catalogue entries. A simultaneous Euclidean similarity leaves all statements unchanged.

Run `node replay-ten-covers.mjs` beside the coordinate tables. The witness table complements the full three-rare certificates saved in the same directory.
