# Complete classification of the five additional primitive curves

Each curve below has exactly the three positive inputs listed, over all positive input heights.

| Coefficients | Complete positive inputs |
| --- | --- |
| `(1, 15, 2926)` | `8`, `24`, `194` |
| `(1, 14, 2717)` | `120`, `193`, `360` |
| `(1, 14, 37843)` | `120`, `360`, `2702` |
| `(1, 2926, 567645)` | `8`, `24`, `193` |
| `(1, 37843, 102251787)` | `120`, `360`, `2701` |

The additional input on each curve is its regular moving input, given by `(c-a-b)/(ab)`. The other two inputs come from the primitive normalization of the common Pell coefficient sequence.

All five complete Pell covers were independently replayed against the exact verifier at source `a7d801d21180abfd488d256b9ed38d8c50e355ba`. Their square-class counts total twelve. Every returned input and square root was checked directly.

Run `node complete-five.mjs` from this directory to repeat all five unrestricted-height classifications.
