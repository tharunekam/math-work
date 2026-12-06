"""Build the five-module certificate with the pinned Lean binary passed in argv[1]."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shutil
import subprocess
import sys
import time

def build(lean, root):
    kernel = root / "kernel"
    paths = [kernel/"HallCertificate.lean", kernel/"ProgressionCertificate.lean",
             kernel/"Hall398.lean", root/"Dilation.lean", kernel/"Dilated398.lean"]
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    assert "version 4.33.1," in version
    result = {"version":version,"modules":[],
              "conclusion":"At the specified offset every successful tuple length L obeys 1488*floor(n/398)+1 <= L, for all n>=398."}
    with TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp, MALLOC_ARENA_MAX="1")
        for path in paths:
            shutil.copyfile(path,Path(temp)/path.name)
            args = ["-j1","-M","1200","-o",path.with_suffix(".olean").name,path.name]
            for attempt in range(4):
                run = subprocess.run([lean,*args],cwd=temp,env=env,text=True,capture_output=True)
                if run.returncode != -9 or attempt == 3:
                    break
                time.sleep(2**attempt)

            if run.returncode or "sorryAx" in run.stdout or "warning:" in run.stdout:
                raise RuntimeError((path.name,run.returncode,run.stdout,run.stderr))
            result["modules"].append({"file":path.name,"sha256":sha256(path.read_bytes()).hexdigest(),
                "command":["lean",*args],"exit":run.returncode,"stdout":run.stdout,"stderr":run.stderr})
    assert "Erdos711Finite.dilated_398" in result["modules"][-1]["stdout"]
    return result

if __name__ == "__main__":
    root = Path(sys.argv[2]) if len(sys.argv)>2 else Path(__file__).resolve().parent
    print(json.dumps(build(str(Path(sys.argv[1]).resolve()),root),indent=2))
