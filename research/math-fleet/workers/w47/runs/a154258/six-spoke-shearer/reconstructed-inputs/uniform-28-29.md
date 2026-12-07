# Uniform 28/29 six-spoke exclusion

The preceding census proves 27/28 even six-spoke sets at budget 28 and 25/28 odd six-spoke sets at budget 29. The 125 certified triple factors now close the four remaining rows. The full finite-model result is 28/28 even at 28 higher-support groups and 28/28 odd at 29. Each of the four improved rows has a single fixed free-coordinate set and a zero-loss choice available to every orientation. The two independent matching-polynomial implementations agree on all 43 budget values. At the target budget the counts are listed below.

| Input parity | Spokes | Free spokes | Survivor lower bound | Grid size | Orientations |
|---|---|---|---:|---:|---:|
| odd | 7, 11, 13, 19, 23, 29 | 11, 13, 19, 29 | 11743244151 | 1577669124710 | 350 |
| odd | 7, 11, 13, 17, 23, 29 | 11, 13, 23, 29 | 8401143729 | 1694627919250 | 350 |
| even | 7, 11, 13, 17, 19, 23 | 11, 13, 19, 23 | 7854927042 | 707453662440 | 720 |
| odd | 7, 11, 13, 17, 19, 23 | 11, 13, 19, 23 | 3663711918 | 731531927875 | 50 |

The four rows together require 131,072 endpoint calculations per implementation. `node replay-uniform-28-29.js` verifies the new calculation after its predecessor's receipts. This certificate is for squarefree six-component split-period covers, with the stated budget. The unbounded pointwise assertion is still open.
