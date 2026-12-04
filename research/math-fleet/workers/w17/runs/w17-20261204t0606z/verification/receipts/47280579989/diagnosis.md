# Failed helper check: simplifier order

Evidence commit: `9916e0d465dea4d4aaf7f219a20cfefec7aeffb9`.
Run: https://github.com/tharunekam/math-work/actions/runs/47280579989

The Lean kernel command exited 1. In the pivot branch, unrestricted `simp` transformed the complement sum before the proved mass identity could rewrite it. The current patch uses `simp only` for the two conditionals, rewrites the mass identity, then uses `ring`.

This is a failed receipt, not verification. The full claimed theorem still contains one `sorry`; no upstream acceptance or completed proof is asserted. The two dependent helper axiom reports include `sorryAx` because elaboration failed. All four helpers must be checked again at the patched commit.
