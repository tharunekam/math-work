"""Restore the exact source archive from the Gist without extra dependencies."""
from pathlib import Path
import base64,hashlib,json,sys
root=Path(__file__).resolve().parent
info=json.loads((root/'chunks.json').read_bytes())
data=b''.join(base64.b64decode((root/n).read_bytes().strip(),validate=True) for n in info['chunks'])
assert len(data)==info['bytes'] and hashlib.sha256(data).hexdigest()==info['sha256']
target=Path(sys.argv[1] if len(sys.argv)>1 else 'A214294-32-Lean.zip')
if target.exists() and target.read_bytes()!=data:raise RuntimeError('destination contains a different file')
target.write_bytes(data)
print(target,len(data),info['sha256'])
