#!/usr/bin/env python3
"""Replay the independent finite and uniform certificates in the recorded table."""
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
rows=json.loads((here/"receipts.json").read_text())
for row in rows:
    u,V,d=row["u"],row["V"],row["digits"]
    finite=json.loads(subprocess.check_output(
        ["node",str(here/"finite.mjs"),str(u),str(V-1),str(d)],text=True))
    assert finite==row["finite"] and not finite["witnesses"]
    text=subprocess.check_output(
        [sys.executable,str(here/"pade-gap.py"),str(V),str(d),"--u",str(u)],text=True)
    lines=text.splitlines()
    assert lines[-1]==f"all larger odd v certified {u} {V} {d} {row['steps'][-1][0]}"
    steps=[[int(s.split()[1]),s.split()[-1]] for s in lines if s.startswith("degree ")]
    assert steps==row["steps"]
    print(f"u={u}: B>10^{d} for every v; {finite['ratios']} continued fractions; Padé degree {steps[-1][0]}")
