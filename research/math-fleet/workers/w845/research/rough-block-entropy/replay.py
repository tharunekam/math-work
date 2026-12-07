from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
data=subprocess.check_output([sys.executable,"-I",str(here/"certify.py")])
assert data==(here/"receipt.txt").read_bytes()
print(data.decode(),end="")
