"""Specialize both production instruction readers to every pinned W402 archive."""
import argparse
from pathlib import Path
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("original", type=Path)
parser.add_argument("window", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
subprocess.run([sys.executable, str(here / "make_production.py"), str(args.original),
                str(args.window), str(args.output)], check=True)
for n in range(3,22):
    label = f"{n:02d}"
    path = args.output / ("P" + label + ".lean")
    text = path.read_text().replace("import ActualNatural", "import Instructions")
    name = "PageWindow.Archive.P" + label
    claims = """theorem wire_readers_correct (position offset : Nat) :
    a.destination position offset = b.destination position offset ∧
    (convert (a.step position offset).1, (a.step position offset).2) = b.step position offset :=
  ⟨same_destination a new pages position offset, same_step a new pages position offset⟩

"""
    text = text.replace("end " + name, claims + "end " + name)
    text = text.replace(".natural_correct\n", ".wire_readers_correct\n")
    path.write_text(text)
