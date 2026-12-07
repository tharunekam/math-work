"""Emit the base and supplemental numerical or geometric anchor sources.
Usage: python emit_all_anchor_sources.py (numeric|geometric) models.tsv target_directory
"""
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
atlas=here.parent.parent/"four-colour-amalgamation"
kind=sys.argv[1]
if kind not in {"numeric","geometric"}:
    raise ValueError("Choose numeric or geometric")
script="emit_lean.py" if kind=="numeric" else "emit_geometry.py"
subprocess.run([sys.executable,str(atlas/script),sys.argv[2],sys.argv[3],str(here)],check=True)
