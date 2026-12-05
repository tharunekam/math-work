"""Compile W114's existing outer 43 proof with W406's reflected one-step rule."""
import argparse
import hashlib
import re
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


def independent(evidence):
    """Retain every original numerical derivation independent of the four zero witnesses and the 47 branch."""
    source = render(evidence, compact=True)
    source = source.replace("import MathFleet.W114.Branch61Compact\n", "")
    source = source.replace("MathFleet.W406.ReflectedOuter", "MathFleet.W406.IndependentOuter")
    begin = re.compile(r"(?m)^(?:set_option [^\n]+ in\n)*private theorem v(\d+)\b")
    matches = list(begin.finditer(source))
    known = set()
    pieces = [source[:matches[0].start()]]
    for i, m in enumerate(matches):
        end = matches[i+1].start() if i+1 < len(matches) else source.index("theorem finish43 ")
        block = source[m.start():end]
        number = int(m[1])
        if "ZeroThree.Branch61Compact.closed_" in block or number == 33:
            continue
        row = re.search(r"finish s(\d+) ⟨[^⟩]+⟩ \[([s\d,]*)\]", block)
        if not row or int(row[1]) != number:
            raise ValueError("unrecognised W114 outer proof v"+str(number))
        children = [int(k[1:]) for k in row[2].split(",") if k]
        if all(k in known for k in children):
            known.add(number)
            pieces.append(block)
    expected = {4,5,7,9,10,11,13,14,16,17,18,20,22,23,24,25,26,29,30,31,32}
    if known != expected:
        raise ValueError("changed W114 dependencies in the independently closed outer rows")
    states = {int(m[1]): m.groups()[1:] for m in re.finditer(
        r"private def s(\d+) : Child := \((\d+),(\d+),(\d+),\[([0-9,]+)\]\)", source)}
    for n in (29,30,31,32):
        b,c,d,fs = states[n]
        pieces.append(f"/-- The verified level-45 outer child at {b}. -/\n"
                      f"theorem closed{b} : Derives 45 {b} {c} {d} {{{fs}}} := by\n"
                      f"  have h : Derives 45 {b} {c} {d} ([{fs}] : List ℕ).toFinset := v{n}\n"
                      f"  have eq : ([{fs}] : List ℕ).toFinset = ({{{fs}}} : Finset ℕ) := by decide\n"
                      "  exact eq ▸ h\n\n")
    pieces.append("end MathFleet.W406.IndependentOuter\n")
    return "".join(pieces)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("output", type=Path, help="target MathFleet/W406/ReflectedOuter.lean")
    parser.add_argument("--compact", action="store_true", help="reuse the four equivalent Branch61Compact theorems")
    args = parser.parse_args()
    args.output.write_text(render(args.evidence, args.compact))
