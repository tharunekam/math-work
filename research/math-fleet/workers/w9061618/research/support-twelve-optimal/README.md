# Optimal colorings of the ten- and eleven-line critical models

Every listed completion on thirteen points has chromatic index exactly twelve. Point 12 lies outside every large line. Its twelve incident pairs therefore occur as distinct lines of the completion, and all twelve need different colors. The supplied assignments achieve this lower bound.

| Large lines | Geometries | Previously assigned thirteen colors | Physical line assignments |
| --- | ---: | ---: | ---: |
| Ten | 5,401 | 213 | 298,222 |
| Eleven | 2,494 | 157 | 139,664 |

The previous 7,525 assignments already used colors 0–11. This packet supplies new twelve-color assignments for the other 370. The algorithm fixes the twelve colors on the pairs through point 12, chooses a remaining line with the fewest available colors, and checks whether the remaining lines at each point admit distinct colors. It assigns each line an ordinary color and validates the finished family. The ten-line and eleven-line searches used at most 47 and 45 recursive calls per newly colored model, respectively.

`codes-12.txt` in each rank directory contains every model's index and its full base-sixteen encoding. The digits are read from least significant to most significant in the original large-row order, followed by uncovered pairs in the original checker order. `changed-codes.txt` contains the subset that had used all thirteen colors. The original models come from the sibling `support-twelve-kernel-colorings` packet at math-work commit `c93507485d0b276bdba9605f4094c92578363fc0`.

An independent replay uses Python 3.10+ and Node and verifies both old and new assignments at every pair of intersecting physical lines. From this directory, run the following for each of `ten` and `eleven`.

```sh
python3 verify-optimal-colors.py . ../support-twelve-kernel-colorings output-ten ten --commit "$(git rev-parse HEAD)"
```

Adding `--lean /path/to/lean-4.33.1/bin/lean` compiles the exact original `E19Packed` and `E19FastPacked` modules and then proves one combined palette-12 theorem for the full rank. The full numerical replay and the native Lean verdict are recorded separately. The completeness of the geometric census for all admissible families is being checked in the census induction.
