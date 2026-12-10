"""Preserve checked leaf modules and make every join parametric in fuel."""
from pathlib import Path
import argparse

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("destination", type=Path)
args = parser.parse_args()
source = args.source.read_text()
old = "        pre=[f'import {d}' for d in sorted(join_dependencies)]"
new = "        pre=['import ClassifierFuel']+[f'import {d}' for d in sorted(join_dependencies)]"
assert source.count(old) == 1
source = source.replace(old, new)
old = """        joins.extend([f'def {nm} : InputState := {st}',f'theorem {nm}Ok : programAt {96-depth} {nm} = true := by',
                      f'  change (programAt {95-depth} {y} && programAt {95-depth} {n0}) = true',
                      f'  simp only [{y}Ok, {n0}Ok, Bool.and_self]',''])"""
new = """        joins.extend([f'def {nm} : InputState := {st}',
                      f'theorem {nm}Step (fuel : Nat) :',
                      f'    programAt (fuel + 1) {nm} = (programAt fuel {y} && programAt fuel {n0}) := by rfl',
                      f'theorem {nm}Ok : programAt {96-depth} {nm} = true :=',
                      f'  programAt_of_step ({nm}Step {95-depth}) {y}Ok {n0}Ok',''])"""
assert source.count(old) == 1
source = source.replace(old, new)
args.destination.write_text(source)
