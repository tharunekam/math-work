# Sharp sensitivity of the first period-32 position

There are two finite, nonzero rightful white-left initial rows differing in exactly one cell for which the first moving columns of least period 32 are 87,868 and 894,236. Their gap of **806,368 columns** is maximal even when the two initial rows can differ arbitrarily. The extremal positions are respectively the smallest and largest members of the complete sixteen-location census in FIRST-PERIOD-32.md.

Choose a time-zero slice of the latest branch (binary fork choices 11110110101) through column 894,235, then set all cells to its right to white. Toggle only bit 53,208 in zero-based coordinates to obtain the other seed. Direct whole-register checks give:

| Seed | Prefix width | Time of comparison | Whole register after 32 steps | XOR with register after 16 steps | Top temporal 32-bit word |
| --- | ---: | ---: | --- | --- | ---: |
| Latest branch | 894,236 | 0 | identical | only bit 894,235 | 1,970,637,450 |
| Toggled seed | 87,868 | 46,234 | identical | only bit 87,867 | 217,903,875 |

The 16-step equality of the lower prefix persists by determinism. The full prefix has period 32 and its highest bit differs at a shift of 16. Therefore every preceding column has period dividing 16, and the indicated top column has least eventual period exactly 32. These arguments prove the two individual first positions directly, without relying on completeness of the global census. At width 87,868 the *entire* toggled register at time 46,234 agrees with the singleton register at time 117,324. This equality holds at all later paired times.

Run `node sharp-sensitivity.cjs` to generate the 223,559-digit hexadecimal seed from its compact path, verify the two complete registers and the exact singleton alignment, and print the seed fingerprint. The same pair of extremal positions occurs if the reference seed is initialized at any of the sixteen cyclic phases, as checked in a separate phase sweep. The single-seed stationary-center density is a separate question.
