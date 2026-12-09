# Concrete residue-capture kernel pilot

The pilot instantiates the finite gcd capture argument at sample anchor zero, whose value is nine. It uses all 255 values from the exact Fibonacci sample through index 192 and the original 5148 global profiles.

TenFactorSampleValues.lean binds the literal value table to the six initial values and both Fibonacci formulas. It proves the table's length, pairwise distinctness and first value.

TenFactorAnchor000.lean supplies all 255 multiplication witnesses, 1098 small-factor entries and the 262-element gcd closure. Its computational obligations check all 66810 indexed gcd pairs and all 25 large divisor classes against the original negative-labelled profiles. The final theorem captures every residue class of size greater than two through anchor zero for every prime at least 3000.

TenFactorSmallPrimePilot.lean checks all three residue classes modulo three against original choices zero, two and one. Their sizes are respectively 112, 48 and 95. The generic theorem then captures the class at any anchor.

The source-based independent replay parses the actual Lean literals, regenerates the Fibonacci values using fast doubling, checks every multiplication and closure identity, and compares the exact masks and labels to TenFactorData.lean. The saved output is in residue-capture-pilot-replay.json. Running node check-residue-capture-pilot.cjs reproduces it.

The generic capture module and the concrete three-module pilot contain twenty additional theorem audits. A source-covered native consolidation preserves the five original modules and their 279 audits, producing a nine-module total of 299. Native acceptance is pending.

The generic argument was independently reviewed at commit b03316fbc7c1d94efd73c5aca8e438108d689a98. The original all-anchor witnesses are pinned at 4a7fdf5a24f5eb17a12b138ce61b3e8c430141e0.
