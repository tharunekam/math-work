# Recalibration and independent replay at orders 58–60

The first calculation used a Schur power table calibrated at orders 61–69. The December 6 replacement calibrates at each required order. Two computations agree on the complete small- and medium-displacement handoff. An independent dense transfer also reproduces all signed cofactor lag rows and the interval bounds. The replacement combined receipt has SHA-256 `36ada9dda4971e0f1dce52c46f1bd55623f96667dd894c65560af1e38a5fabc8`.

See `cutoff-58-60.md`, `cutoff-58-60-calibration-audit.md`, `cutoff-58-60-independent.json`, and `cutoff-58-60-dense-audit.json`. Together with the existing higher-order argument, the paper and integer certificates establish the large-order bound from 58. The registered Lean theorem remains open.

## Historical finding before recalibration

The first receipt imported a finite Schur power table from `mixed-interface-wick.js` for orders 61 through 69. Some upper entries are larger at orders 58 through 60. The existing receipt therefore does not certify these three complete orders. The direct lattice and high-displacement inequalities have separate inputs. The small-displacement computation must be repeated with a table certified on the lower range before asserting the unrestricted result. The established upper range starts at 61.
