# The one-black ring at its first wrap

Start Rule 30 on the integer line with one black cell at the origin. Start the same rule on a ring of n sites with one marked black cell. All observations below refer to that marked site.

The two evolutions agree through time n−1. At time n they agree exactly when the n earlier cells on the inward diagonal from the east are all white. That test can be read entirely on the same ring, at positions −1−t modulo n and times 0≤t<n. Every odd n yields opposite bits. More generally, agreement requires divisibility by 8, and circumference 8 does give agreement.

The proof separates the two endpoints of the radius-n light cone. Flipping its western endpoint always changes the apex, while a change at the eastern endpoint propagates only through white cells on its unique inward path. On the exceptional ray, the adjacent column update is an XOR sum. This gives an exact integer prefix identity and a signed statistic whose two lifts cancel at each even right-front period record. The single-seed center-column density and the diagonal average remain open.

Nine new Lean modules contain 34 axiom audits. The manifest lists the 24-module transitive closure and the expected 74 audit lines. From a checkout with the pinned Lean 4.33.1 executable on PATH, run `python3 research/lefttosolve/rule30/first-wrap/check.py`. To save every command and its stdout, add `--receipt proof-receipt.json`. No external software packages are needed for these modules.

The whole-circumference computational scan and the separate full-catalogue adapter are tracked on the W383 worker branch. This package uses the generic Rule 30 evolution law and identifies the precise singleton initial condition.
