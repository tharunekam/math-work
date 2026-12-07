"""Restore the ordinary UTF-8 JSON inputs and check their exact gzip integrity."""
import base64,gzip,json
from pathlib import Path
p=Path(__file__).resolve().parent
for name,desc in json.loads((p/'transport.json').read_bytes()).items():
 src=p/(name+'.gz.b64');data=gzip.decompress(base64.b64decode(src.read_bytes()))
 if len(data)!=desc['bytes']:raise ValueError(name)
 (p/name).write_bytes(data)
print('restored exact compressed inputs')
