"""Emit standalone Big-Endian page declarations and proof obligations from canonical candidate bytes."""
from hashlib import sha256
from pathlib import Path
import ast
import argparse
import re

parser=argparse.ArgumentParser()
parser.add_argument("candidate", type=Path)
parser.add_argument("output", type=Path)
args=parser.parse_args()
raw=args.candidate.read_bytes()
if sha256(raw).hexdigest()!="2a18386dfc784f810553f06d42f508d3ef456eee6ef856481448d8dde2e92fde":
    raise ValueError("unexpected page-reader candidate")
src=raw.decode()
sections = re.findall(
    r"(?m)^namespace W402\.LongestPath\.Fixed\.P(\d\d)\s*\n+"
    r"(private def page \([^)]*\) : Nat :=\n[^\n]+)\n", src)
if [int(s[0]) for s in sections] != list(range(3,22)):
    raise ValueError("expected one page declaration for each of the nineteen graph orders")
out=["import PageWindow", "", "namespace PageWindow.Actual", ""]
pages=0
for label,definition in sections:
    # Every branch in the generated page functions is constant.
    for literal,shift in re.findall(r'(0x[\da-f]+)(?: <<< (\d+))?',definition):
        if (int(literal,16)<<int(shift or 0)).bit_length()>4096:
            raise ValueError("over-wide literal in P"+label)
        pages+=1
    out.extend([
        "namespace P"+label, definition, "",
        "theorem page_bounded (i : Nat) : page i < 2^4096 := by",
        "  unfold page", "  repeat' split", "  all_goals decide +kernel", "",
        "theorem correct (offset width acc : Nat) (short : width ≤ 4096) :",
        "    takeBits (streamBit page) width offset acc =",
        "      (2^width * acc + window page offset width, offset+width) :=",
        "  takeBits_window page page_bounded offset width acc short", "",
        "end P"+label, ""])
out.extend(["end PageWindow.Actual","","#print axioms PageWindow.Actual.P21.correct",""])
args.output.write_text("\n".join(out))
print(f"{len(sections)} page tables; {pages} literal leaves; SHA-256 {sha256(args.output.read_bytes()).hexdigest()}")
