"""Build a transient input tree for the existing strict graph-module verifier."""
import hashlib,json,shutil,sys
from pathlib import Path
worker=Path(__file__).resolve().parents[1]
stage=Path(sys.argv[1]).resolve()
manifest=worker/'local-balls/geometry-inputs.json'
for name,spec in json.loads(manifest.read_text()).items():
    original=worker/spec['path']
    data=original.read_bytes()
    assert hashlib.sha256(data).hexdigest()==spec['sha256'],name
    target=stage/spec['path']
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(data)
shutil.copyfile(manifest,stage/'local-balls/kernel-inputs.json')
shutil.copyfile(worker/'local-balls/verify_modules.py',stage/'local-balls/verify_modules.py')
