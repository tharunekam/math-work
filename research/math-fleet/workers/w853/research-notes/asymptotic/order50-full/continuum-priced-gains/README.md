# Direct gain pricing on the order-50 continuum

Run `node run.js` here. The verifier computes a lower bound on the actual weighted capacity gain at both bounds of each shelf using the permutation dual for order 50. It injects the resulting integer (10⁻⁷ scale) into the exact weighted block and verifies each normalized lower against 1.19330. The minimum for .054 ≤ L/50² ≤ .126 is 1.1993769. The remaining capacity and reflection ranges are checked in the same execution.
