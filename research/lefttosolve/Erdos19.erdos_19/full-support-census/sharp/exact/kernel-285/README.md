The nine original Lean 4.33.1 module runs verify all 285 degree-ten extremal upper bounds on the full thirteen-point census. The 36 audited theorems use only the three standard axioms. Each concrete row encodes full conflict-free coloring by up to ten colors on the completed finite line system. The original source and full diagnostic stream for every module are included. The data file is the degree-ten certificate on math-work main, merged in PR 659.

Use the pinned upstream Lean compiler 4.33.1 at revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. From this directory run the following commands. The Python generator checks the SHA-256 of the literal input before packing each color.

```sh
export LEAN_PATH="$PWD"
lean -j1 -DElab.async=false -DwarningAsError=true -o E19Packed.olean E19Packed.lean
lean -j1 -DElab.async=false -DwarningAsError=true -o E19FastPacked.olean E19FastPacked.lean
python3 ../check-285.py "$PWD/replay" "$(command -v lean)" "$PWD"
```

The shared packed checker originates from W9061618 at e65357e8f33c6bbed364f8b13e544e6ce54e707b. Its `keys` appends precisely the ordinary pairs omitted by all large lines. Its `good` predicate tests cover, color limit, and conflicts over the complete line set.
