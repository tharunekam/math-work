"""Attach the checked disjoint-divisor arithmetic to the compact directed congruence proof."""

import re
import sys
from pathlib import Path

build=Path(sys.argv[1])
for parity in [0,1]:
    graph=f"Catalog8Parity{parity}"
    source=build/("Core"+graph+".lean")
    text=source.read_text().replace("public import "+graph+"Graph\n",
        "public import Bit"+graph+"\npublic import CoreFromClear\n")
    start=text.index("  apply from_accepted_catalog")
    intro=text.index("  intro j\n",start)
    tail=text.index("\n#print axioms",intro)
    row_match=re.search(r"have h : RowFacts 8 ([01]) (\d+)",text[intro:tail])
    assert row_match and int(row_match[1])==parity
    limit=row_match[2]
    proof=text[intro+len("  intro j\n"):tail].strip("\n")
    proof="\n".join("  "+line for line in proof.splitlines())
    result=f"""  have rowFacts (j : Fin {378 if parity==1 else 435}) :
      RowFacts 8 {parity} {limit} (stamp j) (conflicts j) := by
{proof}
  obtain ⟨r,clear⟩ := Directed.covers n
  exact from_clear_row _ _ (rowFacts (rowId r)) size parityEq clear
"""
    source.write_text(text[:start]+result+text[tail:])
