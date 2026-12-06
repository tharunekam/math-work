"""Rebuild the finite triangle-packing calculation for E333/A91/h=4,...,9."""
import hashlib,json,subprocess,tempfile
from pathlib import Path
base=Path(__file__).resolve().parent
def digest(v):return hashlib.sha256(v).hexdigest()
def invoke(tool,h,input=None):
    x=subprocess.run([str(tmp/tool),str(h)],input=input,capture_output=True,check=True)
    return x.stdout,x.stderr.decode()
records={}
with tempfile.TemporaryDirectory() as d:
    tmp=Path(d)
    for f in ['triangle_rows','triangle_codegrees','maximal_single','maximal_pair']:
        subprocess.run(['c++','-O3','-std=c++20',str(base/(f+'.cpp')),'-o',str(tmp/f)],check=True)
    for h in range(4,10):
        row,_=invoke('triangle_rows',h)
        strong,_=invoke('triangle_codegrees',h,row)
        smallest=min(int(r.split()[8]) for r in strong.splitlines())
        assert 3*smallest>h
        one,_=invoke('maximal_single',h)
        assert one.decode().strip()==f'H {h} single maximum matching patterns 0'
        pair,_=invoke('maximal_pair',h,strong)
        assert pair.decode().strip().endswith(' hit 0')
        records[h]=dict(raw_rows=row.count(b'\n'),raw_sha256=digest(row),strong_rows=strong.count(b'\n'),strong_sha256=digest(strong),minimum_d=smallest,single=one.decode().strip(),pair=pair.decode().strip())
        print(json.dumps(records[h]),flush=True)
file=base/'receipt.json'
if file.exists():assert json.loads(file.read_text())=={str(h):v for h,v in records.items()}
else:file.write_text(json.dumps(records,indent=2)+'\n')
