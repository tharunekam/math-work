"""Compare all 515 Lean input records with the pinned physical native-table bank."""
from hashlib import sha256
from pathlib import Path
import json,re,struct,sys
bank=Path(sys.argv[1]).read_bytes();lean=Path(sys.argv[2]).read_bytes()
assert sha256(bank).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
expected=[]
for m,i,*args in struct.iter_unpack('<BH'+'HH'*13,bank):
    if m==19:
        values=dict(zip(args[::2],args[1::2]))
        expected.append((i,values[112],values.get(1040),values.get(1409)))
def opt(src):return None if src=='none' else int(src[6:-1])
pattern=r'⟨(\d+), (\d+), (none|\(some \d+\)), (none|\(some \d+\))⟩'
recovered=[(int(i),int(t),opt(a),opt(b)) for i,t,a,b in re.findall(pattern,lean.decode())]
assert recovered==expected and len(expected)==515
assert [r for r in expected if r[1] in (1708,1148)]==[(2815,1708,None,0),(4225,1148,135,None)]
print(json.dumps({'native_sha256':sha256(bank).hexdigest(),'lean_source_sha256':sha256(lean).hexdigest(),'native19_rows':515,'selected':[[2815,1708,None,0],[4225,1148,135,None]]}))
