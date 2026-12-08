"""Extract the nineteen original page definitions and produce short independent kernel checks."""
import argparse
from hashlib import sha256
from pathlib import Path
import re

parser = argparse.ArgumentParser()
parser.add_argument("candidate", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
raw = args.candidate.read_bytes()
if sha256(raw).hexdigest() != "2a18386dfc784f810553f06d42f508d3ef456eee6ef856481448d8dde2e92fde":
    raise ValueError("unexpected page-reader candidate")
sections = re.findall(r"(?m)^namespace W402\.LongestPath\.Fixed\.P(\d\d)\s*\n+"
                      r"(private def page \([^)]*\) : Nat :=\n([^\n]+))\n", raw.decode())
if [int(label) for label, _, _ in sections] != list(range(3, 22)):
    raise ValueError("expected exactly nineteen page definitions")
args.output.mkdir(exist_ok=True)
choice = """private theorem choice (p : Prop) [Decidable p] {x y : Nat}
    (yes : x < 2^4096) (no : y < 2^4096) : (if p then x else y) < 2^4096 := by
  split <;> assumption"""
token = re.compile(r"\(if i < (\d+) then|(else)|(\))|(\(0x[\da-f]+ <<< \d+\)|0x[\da-f]+|0)")
total = 0
for label, definition, expression in sections:
    tokens = list(token.finditer(expression))
    if "".join(expression.split()) != "".join("".join(t[0].split()) for t in tokens):
        raise ValueError("unexpected page table syntax")
    def derive(pos):
        global total
        t = tokens[pos]
        if t[1] is None:
            if t[4] is None:
                raise ValueError("expected page literal")
            literal = re.fullmatch(r"\(?(0x[\da-f]+|0)(?: <<< (\d+))?\)?", t[4])
            if (int(literal[1], 0) << int(literal[2] or 0)).bit_length() > 4096:
                raise ValueError("page is wider than 4096 bits")
            total += 1
            return "(by decide +kernel)", pos + 1
        yes, after_yes = derive(pos + 1)
        assert tokens[after_yes][2] == "else"
        no, after_no = derive(after_yes + 1)
        assert tokens[after_no][3] == ")"
        return "(choice (i < " + t[1] + ") " + yes + " " + no + ")", after_no + 1
    proof, consumed = derive(0)
    if consumed != len(tokens):
        raise ValueError("unconsumed tokens")
    code = "\n".join(["import PageWindow", "", "namespace PageWindow.Actual.P" + label, "",
                      definition, "", choice, "", "set_option maxHeartbeats 1600000 in",
                      "theorem page_bounded (i : Nat) : page i < 2^4096 := by",
                      "  unfold page", "  exact " + proof, "",
                      "theorem correct (offset width acc : Nat) (short : width ≤ 4096) :",
                      "    takeBits (streamBit page) width offset acc =",
                      "      (2^width * acc + window page offset width, offset+width) :=",
                      "  takeBits_window page page_bounded offset width acc short", "",
                      "end PageWindow.Actual.P" + label, "",
                      "#print axioms PageWindow.Actual.P" + label + ".correct", ""])
    (args.output / ("P" + label + ".lean")).write_text(code)
print(f"{len(sections)} tables, {total} literal leaves")
