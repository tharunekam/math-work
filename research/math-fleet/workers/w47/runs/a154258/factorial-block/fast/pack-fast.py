"""Use checked modular identities for the canonical Lucas proof instances."""
import argparse
import json
import re
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("combined",type=Path)
parser.add_argument("output",type=Path)
options=parser.parse_args()
here=Path(__file__).resolve().parent
source=options.combined.read_text()
bridge=(here/"FastBridge.lean").read_text().split("public section\n",1)[1]
bridge,_,_=bridge.partition("\n#print axioms ")
source=source.replace("public import LucasCheck","public import LucasCheck\npublic import FastAll")
source=source.replace("public import Mathlib.Data.Nat.Fib.Basic","public import Mathlib.Data.Nat.Fib.Basic\nimport Mathlib.Tactic.NormNum.Prime")
source=source.replace("public section\n","public section\n"+bridge+"\n\n",1)
instance=re.compile(r"(?m)(^theorem p(\d+) : Nat.Prime \d+ :=\n  )prime_of_checks ([^\n]+)\n(    [^\n]+?) \(by decide\) \(by decide\)$")
def use_checked(match):
    prefix,p,arguments,remaining=match.groups()
    return f"{prefix}Fast.prime_of_fast_checks {arguments}\n{remaining} Fast.checks{p}.1 Fast.checks{p}.2"
source,count=instance.subn(use_checked,source)
assert count==218,count
source,count=re.subn(r"(?m)(^theorem p\d+ : Nat.Prime \d+ := by )decide$",r"\1norm_num",source)
assert count==131,count
branch="by first | exact Or.inl (Nat.odd_iff.mpr (by decide)) | exact Or.inr (Nat.odd_iff.mpr (by decide))"
witnesses=json.loads((here.parent/"64-32.json").read_text())["witnesses"]
assert source.count(branch)==len(witnesses)==33
for _,_,s,t,_ in witnesses:
    assert s%3 or t%3
    side="inl" if s%3 else "inr"
    source=source.replace(branch,f"Or.{side} (Nat.odd_iff.mpr (by decide))",1)
source+="\n#print axioms A154258.Block.Lucas.Fast.prime_of_fast_checks\n"
options.output.write_text(source)
