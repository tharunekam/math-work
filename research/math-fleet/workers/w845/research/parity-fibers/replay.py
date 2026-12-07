from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
out=subprocess.check_output([sys.executable,"-I",str(here/"templates.py")])
assert out==(here/"templates.txt").read_bytes()
out=subprocess.check_output([sys.executable,"-I",str(here/"check.py")])
assert out==(here/"checks.txt").read_bytes()
print(out.decode(),end="")
