from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
for script,expected in (("classify.py","certificate.json"),("small-blocks.py","blocks.json"),("independent.py","independent.txt")):
    actual=subprocess.check_output([sys.executable,"-I",str(here/script)])
    if actual!=(here/expected).read_bytes():
        raise RuntimeError(f"replay mismatch for {script}")
    print(f"{script} verified",flush=True)
