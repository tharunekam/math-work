"""Check the exact two-cell packet with stdlib. Add --replay for a clean Lean build."""
from pathlib import Path
import argparse, hashlib, io, json, os, subprocess, tarfile, tempfile
D=Path(__file__).resolve().parent
rec=json.loads((D/'receipt.json').read_text())
digest=lambda b:hashlib.sha256(b).hexdigest()
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('--replay',action='store_true')
args=cli.parse_args()
def check(cond,label):
    if not cond:raise ValueError(label)
parts=[]
for i,part in enumerate(rec['archive']['parts']):
    b=(D/('native.tar.gz.part-'+str(i))).read_bytes()
    check(i==part['index'] and len(b)==part['size'] and digest(b)==part['sha256'],'part '+str(i))
    parts.append(b)
data=b''.join(parts)
check(digest(data)==rec['archive']['sha256'] and len(data)==rec['archive']['bytes'],'archive')
payload={}
with tarfile.open(fileobj=io.BytesIO(data),mode='r:gz') as tar:
    for f in tar:
        check(f.isfile() and f.name==Path(f.name).name and f.name not in payload,f.name)
        payload[f.name]=tar.extractfile(f).read()
check(sorted(payload)==rec['archive']['members']==sorted([*rec['sources'],*rec['objects']]),'members')
for n,meta in {**rec['sources'],**rec['objects']}.items():
    check(len(payload[n])==meta['bytes'] and digest(payload[n])==meta['sha256'],n)
    if n.endswith('.lean') and n!='PureNumericDefault.lean':check((D/n).read_bytes()==payload[n],n)
reg=next(p/rec['registered_source'] for p in D.parents if (p/rec['registered_source']).is_file())
check(digest(reg.read_bytes())==rec['registered_sha256'],'frozen candidate')
piece=b''.join(payload['PureNumericDefault.lean'].splitlines(True)[32:4432])
check(piece==b''.join(reg.read_bytes().splitlines(True)[2:4402]) and digest(piece)==rec['region']['sha256'],'shared body')
print('Archive, 6 source files, 5 compiler outputs and registered region authenticated.',flush=True)
if args.replay:
    with tempfile.TemporaryDirectory() as work:
        for n in rec['sources']:(Path(work)/n).write_bytes(payload[n])
        env={**os.environ,'LEAN_PATH':work}
        for i,c in enumerate(rec['commands']):
            if i==3:
                check(c['exit']==1 and 'excessive memory' in c['stdout'],'expected failed low-cap attempt')
                continue
            check(c['exit']==0 and c['argv'][0] in ['lean','leanchecker'],'bad receipt')
            v=subprocess.run(c['argv'],cwd=work,env=env,capture_output=True,text=True,check=True,timeout=180)
            check((v.stdout,v.stderr)==(c['stdout'],c['stderr']),'output '+str(i))
            if 'obj' in c:check(digest((Path(work)/c['argv'][-2]).read_bytes())==c['obj'],'object '+str(i))
            print(i,'OK',c['argv'][-1],flush=True)
