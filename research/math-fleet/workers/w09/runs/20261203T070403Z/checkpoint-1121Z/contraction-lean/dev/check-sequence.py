"""Run individual original-wrapper checks sequentially and stop on first error."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent.parent
for name in sys.argv[1:]:
    print('Checking ' + name, flush=True)
    subprocess.run([sys.executable, str(root / 'check.py'), name + '.lean'], check=True)
