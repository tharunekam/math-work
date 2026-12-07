"""Use one checked, normalized equality for each resolution step within an archive."""

import argparse
from pathlib import Path

def transform(s):
    a=s.index("private def batchRows")
    b=s.index("\nend Fleet107",a)
    trail=(Path(__file__).parent / "Trail.lean.inc").read_text()
    if "private def extendArchive (d : Array Nat) (a : Archive) (n : Nat)" not in s[a:b]:
        trail=trail.replace("(a : Archive) (n : Nat) (xs : List Nat)", "(a : Archive) (xs : List Nat)")
        trail=trail.replace("nextId := n\n", "nextId := a.nextId + xs.length\n")
        trail=trail.replace("read := archiveRead a n rows.val", "read := archiveRead a (a.nextId + xs.length) rows.val")
    s=s[:a]+trail+s[b:]
    start=s.index("private def archive1 : Archive")
    old="  apply Subtype.mk\n  conv => rhs; reduce"
    witness="  apply Subtype.mk\n  repeat\n    apply Trail.step\n    · conv => rhs; reduce\n  exact Trail.nil"
    if old not in s[start:]:
        raise ValueError("No archive checkpoints found")
    return s[:start]+s[start:].replace(old,witness)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    a=ap.parse_args()
    text=transform(a.input.read_text())
    a.output.write_text(text)
    print(len(text.encode()),a.output)
