# Pricing physical half assignments on the active corner pairs

At a failed master LP, its dual assigns positive weights to a small set of polarized corner pairs. A physical selector assigns a boxed half independently at each corner. The search can therefore hold the selector fixed outside the incident corners and optimize the others against their actual neighbors in the dual. The output is a new column for the master LP; all accepted portfolios still pass the original integer checker.

At a corner with integer capacities v and mass S, write y for twice its half vector. Choose a full set M and either no pivot or one pivot p with residual r=S−2v(M). Its ordered edge numerator is

```
yᵀAy = 8 Σ_{ij∈E, i<j, i,j∈M} v_i v_j + 4 r v(M∩N(p)).
```

With the other assignments fixed, the dual price has the form field·y + c yᵀAy with c≥0. The candidate generator enumerates every feasible box endpoint at that corner and updates to a strictly cheaper candidate. A feasible endpoint exists at the minimum of the coordinate subproblem: transferring mass between two fractional sites with fixed total gives a concave quadratic (or affine function). Iterating endpoint moves therefore suffices to find a minimizer of that coordinate subproblem. The algorithm uses that fact for candidate discovery. Its coordinate descent need not solve the joint multi-corner problem globally.

Use `makeCornerOracle({rounds:12,starts:4,sweeps:5})` from `active-corner-price.mjs` as the `activeColumnOracle` option to `quickPriceCone`. Instantiate one oracle per chart. The module uses the original physical site ordering for every endpoint. Each newly proposed column enters the LP before more corner pairs are separated.

A genuine 162-corner case in original root 102, owner 2567, pull path [8,6], has an integral 19-term portfolio, including five explicit physical half tables. The original checker accepted all 13,203 mixed prices. The enclosing replay had 71 positive charts, 7,081,720 controls, and 94 pending charts. The native command `node replay-active-corner.mjs` first confirms the original bank alone fails on the actual supplied data and then reproduces all 19 terms exactly. Use `originalPullChart` with the original root and its [8,6] path to reconstruct the supplied ordering directly from the signed constraints.

The original pre-addition root is Git blob `0f108e0bbfa2239d325205013d581add6ff0a8dc` at W113 commit `4037ed21ff1c9dac731521140aaaeb72bb51ae1d`, worker path `notes/higher-vega/target-24543/checkpoints/root-102.json`. Run `node verify-active-corner.mjs /path/to/that/root-102.json` to reconstruct the integer rays, install the 19-term proof at the initially pending location, and recheck the entire original partial tree. The returned native Node 24.22.3 receipt is `active-box-102-8-6-original-root-node.json`.
