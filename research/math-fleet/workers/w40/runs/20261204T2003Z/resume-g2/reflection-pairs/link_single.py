"""Inline the geometric checker, ordinal access, and a verified pair table."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import json, os, subprocess,time
HERE=Path(__file__).resolve().parent
def body(path):
    return '\n'.join(s for s in path.read_text().splitlines() if not (s.startswith('import ') or s.startswith('#print axioms ')))
def main():
    p=ArgumentParser(description=__doc__);p.add_argument('lean',type=Path);p.add_argument('blocks',type=Path)
    p.add_argument('--subset',action='store_true');a=p.parse_args()
    name='W40Pairs61' if a.subset else 'W40Pairs911'
    ns=name if a.subset else 'W40PairData'
    data=a.blocks.resolve();leaf=data/(name+'.lean')
    chk=json.loads((HERE/(name+'-receipt.json')).read_bytes())
    files=[HERE.parent/'ordinal/RuleOrdinal.lean',HERE/'PairCheck.lean',HERE/'FastPair.lean',
           data/'W40PairPaths.lean',*[data/(r['module']+'.lean') for r in chk['parts']],leaf]
    source='import Certificate\n'+'\n'.join(body(q) for q in files)
    source+='\n#print axioms '+ns+'.target\n#print axioms '+ns+'.certified\n'
    target=HERE/('Selected61.lean' if a.subset else 'All911.lean')
    target.write_text(source)
    local=data/target.name;local.write_bytes(target.read_bytes());obj=local.with_suffix('.olean')
    cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',obj.name,local.name]
    start=time.monotonic();r=subprocess.run(cmd,cwd=data,capture_output=True,text=True)
    rec=dict(scope='All '+str(chk['entries'])+' reflected unit closures in one physical Lean source, with generic unordered pair theorem.',
             entries=chk['entries'],version=chk['version'],command=cmd,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,
             seconds=round(time.monotonic()-start,3),source_bytes=len(source.encode()),source_sha256=sha256(source.encode()).hexdigest(),
             entries_sha256=chk['entries_sha256'])
    if not r.returncode:rec['olean_sha256']=sha256(obj.read_bytes()).hexdigest()
    (HERE/(target.stem+'-receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps(rec),flush=True);raise SystemExit(r.returncode)
if __name__=='__main__':main()
