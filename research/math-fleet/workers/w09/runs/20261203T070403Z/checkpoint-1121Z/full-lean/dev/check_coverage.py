"""Check each short coverage batch and release the shared compiler gate between batches."""
import subprocess
import sys
from pathlib import Path
own=Path(__file__).resolve().parent.parent
for p in list(sorted(own.glob('FiniteLicenses[0-9]*.lean')))+[own/'FiniteCoverage.lean']:
    args=[sys.executable, str(own/'check.py'), p.name]
    if p.name!='FiniteCoverage.lean':
        args.append('--dev')
    subprocess.run(args, check=True)
