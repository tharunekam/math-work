"""Compile W114's existing outer 43 proof with W406's reflected one-step rule."""
import argparse
import hashlib
from pathlib import Path

SOURCE_BLOB = "56f5ed3699ca9e8febefa6449fa4a2d749246d34"
SOURCE = Path("research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development/SmallForest.lean")

ORIGINAL = """private theorem finish {l : ℕ} (s : Child) (p : Prices) (cs : List Child)
    (ok : rowCheck s.1 s.2.1 s.2.2.1 s.2.2.2 p cs = true) (ready : Ready l cs) :
    Fits (l+1) s := derive_of_checked ok ready.atMember"""

REFLECTED = """private theorem finish {l : ℕ} (s : Child) (p : MathFleet.W406.PositiveNat.Prices)
    (cs : List Child)
    (ok : MathFleet.W406.PositiveNat.check ZeroThree.compositeTest s.1 s.2.1 s.2.2.1 s.2.2.2 p = true ∧
          MathFleet.W406.PositiveNat.children ZeroThree.compositeTest s.1 s.2.1 s.2.2.1 s.2.2.2 p.cutoff = cs)
    (ready : Ready l cs) : Fits (l+1) s := by
  apply MathFleet.W406.PositiveReflection.derive ok.1
  rw [ok.2]
  exact ready.atMember"""

def render(evidence, compact=False):
    data = (evidence / SOURCE).read_bytes()
    actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if actual != SOURCE_BLOB:
        raise ValueError(f"unexpected SmallForest source {actual}")
    source = data.decode()
    if source.count(ORIGINAL) != 1 or source.count("  finish s") != 29:
        raise ValueError("unexpected outer certificate structure")
    source = source.replace("import MathFleet.W114.PositiveCheck", "import MathFleet.W406.PositiveReflection")
    source = source.replace("MathFleet.W114.SmallForest", "MathFleet.W406.ReflectedOuter")
    source = source.replace("open MathFleet.W114.PositiveCheck", "open MathFleet.W114 MathFleet.W114.PositiveCheck", 1)
    source = source.replace(ORIGINAL, REFLECTED)
    if not compact:
        # W114 pinned run 47491940060 already certified these very same four
        # zero-three hypotheses using its explicit Branch61 certificate.
        source = source.replace("import MathFleet.W114.Branch61Compact", "import MathFleet.W114.Branch61Zero")
        source = source.replace("ZeroThree.Branch61Compact.closed_", "ZeroThree.Branch61.closed_")
    return source

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("output", type=Path, help="target MathFleet/W406/ReflectedOuter.lean")
    parser.add_argument("--compact", action="store_true", help="reuse the four equivalent Branch61Compact theorems")
    args = parser.parse_args()
    args.output.write_text(render(args.evidence, args.compact))
