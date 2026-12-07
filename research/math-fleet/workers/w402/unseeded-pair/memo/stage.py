"""Stage the original placement modules, the cache soundness proof, and its first actual copy."""
from pathlib import Path
import hashlib, json, shutil, sys
here = Path(__file__).resolve().parent
worker = here.parents[1]
stage = Path(sys.argv[1]).resolve()
rows = json.loads((here / "kernel-inputs.json").read_bytes())
for name, row in rows.items():
    raw = (worker / row["path"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["sha256"], name
    target = stage / row["path"]
    target.parent.mkdir(exist_ok=True, parents=True)
    target.write_bytes(raw)
harness = stage / "local-balls"
harness.mkdir(exist_ok=True)
shutil.copyfile(here / "kernel-inputs.json", harness / "kernel-inputs.json")
shutil.copyfile(worker / "local-balls/verify_modules.py", harness / "verify_modules.py")
