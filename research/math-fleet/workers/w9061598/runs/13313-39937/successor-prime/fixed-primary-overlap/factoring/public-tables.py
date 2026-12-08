"""Scan two pinned public factor tables. Give their original raw text files as arguments."""
import hashlib
import json
import pathlib
import re
import sys

Z=2**3328+1
C=Z//((2**256+1)*13313*39937)
targets=[Z,C,(13313**64+1)//2,(39937**64+1)//2]
rows=[]
for arg in sys.argv[1:]:
    raw=pathlib.Path(arg).read_bytes()
    terms=set(re.findall(rb"\d+",raw))
    values=sorted({int(x) for x in terms if len(x)>2})
    hits=[[str(v) for v in values if 1<v<n and n%v==0] for n in targets]
    rows.append({"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"tokens":len(values),"hits":hits})
print(json.dumps(rows,indent=2))
