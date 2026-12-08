"""Replay the exact fixed-first-angle elimination with projectively necessary norm components."""
import json,runpy,subprocess,sys,tempfile
from pathlib import Path
P=Path(__file__).parent.resolve();F=runpy.run_path(str(P/'fixed-first-fibers.py'));E=runpy.run_path(str(P/'exact-physical.py'))
def grade(m,q,signed_guards=False):
    h=tuple(map(int,q['h']))
    if m==1 and h in [(-1,1),(0,1),(-3,0,1)]:
        return {'model':m,'h':q['h'],'covered':'vertical-complete.json','unresolved':0}
    d=F['fixed'](m,h,q)
    with tempfile.TemporaryDirectory() as t:
        inp=Path(t)/'fiber.json';out=Path(t)/'interval.json';inp.write_text(json.dumps(d))
        subprocess.run(['node',str(P/'fixed-physical.js'),str(inp),str(out)],check=True);r=json.loads(out.read_text())
    if signed_guards:
        runpy.run_path(str(P/'signed-host-guards.py'))['sieve'](m,d,r)
    e=E['terminal'](d,r);assert len(e)==len(r['tails'])
    return {'model':m,'h':q['h'],'fiber':d,'interval':r,'exact':e,**({'signedGuards':True} if signed_guards else {}),'unresolved':sum(j['unresolved'] for a in e for j in a['pieces'])}
if __name__=='__main__':
    src=Path(sys.argv[1]);d=json.loads(src.read_text());m=int(d[0]['model']);dest=Path(sys.argv[2]);dest.mkdir(exist_ok=True);lo,hi=map(int,sys.argv[3:5])
    for i in range(lo,min(hi,len(d))):
        fp=dest/('row-%03d.json'%i)
        if not fp.exists():
            z=grade(m,d[i],signed_guards=len(d[i]['h'])>=7);tmp=fp.with_suffix('.tmp');tmp.write_text(json.dumps(z,separators=(',',':'))+'\n');tmp.rename(fp)
