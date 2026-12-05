"""Assemble the four-node kernel check without the full Mathlib project."""
import hashlib
import sys
from pathlib import Path

workers = Path("research/math-fleet/workers")
original = workers / "w114/runs/20261205-erdos1052-43-certificate/development/ZeroThree.lean"
proof = workers / "w406/zero/direct/FourNode.lean"
data = original.read_bytes()
git_blob = b"blob " + str(len(data)).encode() + b"\0" + data
if hashlib.sha1(git_blob).hexdigest() != "82d732ecd5aeb21662f95f356ddbd4768f6779de":
    raise SystemExit("Unexpected inherited ZeroThree.lean blob")
source = data.decode()


def span(start, end):
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError("Unexpected source boundary", start, end)
    i = source.index(start)
    return source[i:source.index(end, i)]


def original_line(prefix):
    lines = [s for s in source.splitlines() if s.startswith(prefix)]
    if len(lines) != 1:
        raise ValueError("Unexpected interface declaration", prefix)
    return lines[0]


# The native theorem imports the original module. Here its steps, constructors and
# booleans are copied literally. Only Valid.base needs Mathlib's list product;
# the standalone Nat product implements it for that unused constructor.
preamble = """import Std

local notation "ℕ" => Nat

namespace List
private def prod (xs : List Nat) : Nat := xs.foldr Nat.mul 1
end List

set_option maxRecDepth 32768
"""
goal = proof.read_text().removeprefix("import MathFleet.W114.ZeroThree\n")
parts = [
    preamble,
    span("/- SPDX-License", "/-! Fast pruned"),
    "namespace MathFleet.W114.ZeroThree",
    span("private def primList", "private def sumMask"),
    span("inductive Valid", "abbrev State"),
    original_line("abbrev successorList :="),
    original_line("abbrev nodeTest :="),
    "end MathFleet.W114.ZeroThree",
    goal,
]
Path(sys.argv[1]).write_text("\n\n".join(parts))
