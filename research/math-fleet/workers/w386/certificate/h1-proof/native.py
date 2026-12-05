"""Check a generated geometric proof, optionally splitting a large set of clauses into modules."""
import argparse,hashlib,json,os,resource,subprocess,time
from pathlib import Path
from emit import build,Q
ROOT=Q.parents[2]
LEAN=Path(os.environ.get('LEAN',str(ROOT/'checker-runtime/lean/bin/lean')))
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def run(name,src,db,log):
    args=[str(LEAN),'-j1','-o',str(db),str(src)]
    started=time.monotonic()
    with log.open('w') as out:
        p=subprocess.run(args,env={**os.environ,'LEAN_PATH':f'{Q}:{Q.parent}/native'},stdout=out,stderr=subprocess.STDOUT)
    elapsed=round(time.monotonic()-started,2)
    report=dict(module=name,source_digest=sha(src),seconds=elapsed,exit=p.returncode,log=log.name)
    if p.returncode==0 and db.exists():report['olean_digest']=sha(db)
    print(name,elapsed,p.returncode,flush=True)
    if p.returncode!=0 or 'sorryAx' in log.read_text():raise SystemExit(str(report)+'\n'+log.read_text()[-2000:])
    return report

def parts(key,chunk):
    src=build(key);ns=src.stem;lines=src.read_text().splitlines();first=next(i for i,l in enumerate(lines) if l.startswith('theorem s'))
    blocks=[[l for l in lines[:first]]];counts=[len(blocks[0])];based=blocks[0];del based[0]
    for l in lines[first:]:
        if (l.startswith('theorem s') or l.startswith('theorem p') or l.startswith('theorem endpoint')) and counts[-1]>=chunk:
            blocks.append([]);counts.append(0)
        blocks[-1].append(l);counts[-1]+=1
    outputs=[]
    for n,b in enumerate(blocks):
        mod=ns+'Step'+str(n)
        prev=outputs[-1].stem if outputs else 'EndpointBase'
        pref=['import '+prev]
        if n:pref+=['namespace '+ns,'open W386Endpoint W40Rules W40Coloring W40Atoms','variable {v : Atom → Bool}']
        text='\n'.join(pref+b+(['end '+ns] if n+1<len(blocks) else []))+'\n'
        dest=Q/(mod+'.lean');dest.write_text(text);outputs.append(dest)
    return outputs

def main():
    ap=argparse.ArgumentParser();ap.add_argument('key');ap.add_argument('--size',type=int,default=0)
    a=ap.parse_args();key=a.key;fs=parts(key,a.size) if a.size else [build(key)]
    recs=[]
    for f in fs:
        recs.append(run(f.stem,f,f.with_suffix('.olean'),f.with_suffix('.log')))
    n='W386H1'+key
    audit=Q/(n+'Audit.lean');audit.write_text('import '+fs[-1].stem+'\n#print axioms '+n+'.endpoint\n')
    recs.append(run(n+'Audit',audit,audit.with_suffix('.olean'),audit.with_suffix('.log')))
    report=dict(case=key,toolchain=subprocess.check_output([LEAN,'--version'],text=True).strip(),declaration=n+'.endpoint',fresh_audit=audit.with_suffix('.log').read_text(),source_specs=[sha(Q/(key+'.json')),sha(Q/'EndpointBase.lean'),sha(Q.parent/'native/FiniteRules.lean')],parts=recs)
    (Q/(key+'-native.json')).write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
