"""Prepare the single prerequisite reduction before its four dependent proofs."""
from hashlib import sha1, sha256
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
root,out=map(Path,sys.argv[1:])
manifest=json.loads((here/'manifest.json').read_bytes())
meta=manifest['sha256_utf8_files']
assert list(meta)==['Reduction']
source=(root/'prime-gap-packet/Reduction.lean').read_bytes()
assert len(source)==meta['Reduction']['bytes'] and sha256(source).hexdigest()==meta['Reduction']['sha256']
assert sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()==meta['Reduction']['git_blob']=='6ccecd1c61a7917f93f97794e4f4a866e74cff6b'
out.mkdir(parents=True,exist_ok=True);(out/'Reduction.lean').write_bytes(source)
(out/'manifest.json').write_bytes((here/'manifest.json').read_bytes())
