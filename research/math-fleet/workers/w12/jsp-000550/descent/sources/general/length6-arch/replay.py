"""Verify the exact symbolic, finite, and height receipts."""
from pathlib import Path
import subprocess
import sys
p=Path(__file__).resolve().parent
for source,expected in [('maps.py','maps.txt'),('trace_check.py','trace.json'),('heights.py','heights.json')]:
    run=subprocess.run([sys.executable,str(p/source)],capture_output=True,check=True)
    if run.stderr or run.stdout!=(p/expected).read_bytes():raise SystemExit('receipt mismatch: '+expected)
    print('verified',expected)
