"""Compare every published interface to the deterministic generated source."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

here=Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    out=Path(tmp)
    subprocess.run([sys.executable,str(here/"emit_geometry.py"),sys.argv[1],str(out)],check=True)
    for n in range(6,11):
        name="AmalgamationLevel"+str(n)+".lean"
        if (out/name).read_bytes()!=(here/"public"/name).read_bytes():
            raise SystemExit("different generated source: "+name)
        print("matched",name)
