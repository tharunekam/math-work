"""Generate production packet read theorems from the two pinned candidate archives."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("original", type=Path)
parser.add_argument("window", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
subprocess.run([sys.executable, str(here / "make_reversal.py"), str(args.original),
                str(args.window), str(args.output)], check=True)
def packet_fields(source):
    return dict(re.findall(r"namespace W402\.LongestPath\.Fixed\.P(\d\d)\s*\n+"
                           r"private def page [^\n]*\n[^\n]+\n+"
                           r"def packet : W402\.LongestPath\.Fixed\.Packet :=\n"
                           r"  ⟨page, ([^\n⟩]+)⟩", source.read_text()))

old = packet_fields(args.original)
new = packet_fields(args.window)
assert old == new and sorted(old) == [f"{n:02d}" for n in range(3, 22)]
for label, words in old.items():
    path = args.output / ("P" + label + ".lean")
    text = path.read_text().replace("import FlipBytes", "import ActualNatural")
    end = "end PageWindow.Archive.P" + label
    claims = ("private def a : Original.Packet := ⟨old, " + words + "⟩\n"
              "private def b : Updated.Packet := ⟨new, " + words + "⟩\n\n"
              "theorem natural_correct (tree offset : Nat) :\n"
              "    a.natural tree offset = b.natural tree offset :=\n"
              "  natural_exact a b pages tree offset\n\n")
    text = text.replace(end, claims + end).replace(".bit_correct\n", ".natural_correct\n")
    path.write_text(text)
