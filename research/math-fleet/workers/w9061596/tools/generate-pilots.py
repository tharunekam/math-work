"""Produce comparable pinned-Lean pilots from the immutable 727-piece source."""
from math import gcd
from pathlib import Path
import re
import sys

worker = Path(__file__).resolve().parent.parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else worker / "runs" / "pilots"
out.mkdir(parents=True, exist_ok=True)
source = (worker / "src" / "PrefixChunkedCandidate.lean").read_text()
pattern = r"private def p(\d+) : Certified :=\n  piece \((\d+),(\d+),\[([\d,]*)\],(\d+),(\d+)\) \[([p\d,]*)\] \(by decide \+kernel\)"
states = {}
for ident, num, den, tops, last, spent, frontier in re.findall(pattern, source):
    states[int(ident)] = (int(num), int(den), tops, last, spent, [int(x[1:]) for x in frontier.split(",") if x])
if len(states) != 727:
    raise ValueError("expected 727 ground states")
ancestor = source.split(" from OMAReductions.", 1)[1].splitlines()[0]
header = f"""import PrefixFirstCut

namespace PrefixPilot
open private Prefix1471.table from PrefixFirstCut
open private FastSharp.runOf from OMAReductions.{ancestor}
private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Ground (s : State) (fr : List State) : Prop :=
  FastSharp.runOf 12 8 88 Prefix1471.table fr s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ≠ 0

"""
def literal(i, factor):
    num, den, tops, last, spent, _ = states[i]
    if num % factor or den % factor:
        raise ValueError("nondividing parent multiplier")
    return f"({num // factor},{den // factor},[{tops}],{last},{spent})"

selected = [0, 1, 2, 54, 211, 419, 612, 725]
for label in ["Base", "Serial", "Parallel", "Reduced"]:
    chunks = [header]
    for i in ([] if label == "Base" else selected):
        num, den, _, _, _, frontier = states[i]
        factor = gcd(num, den) if label == "Reduced" else 1
        fr = ",".join(literal(j, factor) for j in frontier)
        proposition = f"Ground {literal(i,factor)} [{fr}]"
        chunks.append("set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n")
        if label == "Serial":
            chunks.append(f"private def g{i} : {{ _u : Unit // {proposition} }} := ⟨(), by decide +kernel⟩\n\n")
        else:
            chunks.append(f"private theorem g{i} : {proposition} := by decide +kernel\n\n")
    chunks.append("end PrefixPilot\n")
    (out / f"PrefixPilot{label}.lean").write_text("".join(chunks))
