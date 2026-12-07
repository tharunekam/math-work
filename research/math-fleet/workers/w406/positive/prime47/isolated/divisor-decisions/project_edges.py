"""Project every original prime-103 successor decision to its minimum Mathlib imports."""
from pathlib import Path
import hashlib
import re

here = Path(__file__).resolve().parent
source = (here / "Decidable103.lean").read_text()
assert hashlib.sha256(source.encode()).hexdigest() == "1ea42c881b4a6579248e80e52167f900a016c2a2045f82e246ee445f0f3f795f"
parts = [
    "module\npublic import Mathlib.Algebra.BigOperators.Group.Finset.Defs\n"
    "public import Mathlib.Data.Finset.Powerset\npublic import Mathlib.Data.Finset.SDiff\n"
    "public import Mathlib.Data.Finset.Card\npublic section\nopen Finset\n",
    source[source.index("namespace MathFleet"):source.index("private abbrev requiredRow")],
    source[source.index("private abbrev slice "):source.index("private theorem ofSlice")],
    source[source.index("private abbrev entry "):source.index("private abbrev specialCase")],
    source[source.index("private abbrev divisorBank"):source.index("private theorem soundFactor")],
    source[source.index("private abbrev edgeEvidence"):source.index("private theorem specialSlice")],
]
definitions = re.findall(r"^private abbrev xs\d+ : Finset ℕ := .+$", source, re.M)
assert len(definitions) == 12
certificates = re.findall(r"^private noncomputable def (cert\d+_edge_\d+_\d+) : (.+)$", source, re.M)
assert len(certificates) == 68
parts.extend(definitions)
parts.extend("private noncomputable def " + name + " : " + body for name, body in certificates)
parts.extend("#print axioms " + name for name, _ in certificates)
parts.append("end MathFleet.W406.CompactTail103")
(here / "All103Edges.lean").write_text("\n\n".join(parts) + "\n")
