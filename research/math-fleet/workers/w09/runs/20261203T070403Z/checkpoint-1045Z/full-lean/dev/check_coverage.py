"""Check each short coverage batch and release the shared compiler gate between batches."""
import subprocess
import sys
from pathlib import Path
own=Path(__file__).resolve().parent.parent
for p in list(sorted(own.glob('FiniteLicenses[0-9]*.lean')))+[own/'FiniteCoverage.lean']:
    subprocess.run([sys.executable, str(own/'check.py'), p.name], check=True)
