import hashlib,runpy,sys
from pathlib import Path
base=Path(__file__).resolve().parent
g=runpy.run_path(str(base/'audit-physical-closure.py'))
data=g['lab'].astype('<u4').tobytes()
out=base/'classes-1352.u32';out.write_bytes(data)
print(len(data),hashlib.sha256(data).hexdigest())
