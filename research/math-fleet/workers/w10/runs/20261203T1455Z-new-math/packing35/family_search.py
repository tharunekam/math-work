"""Unrestricted V packing searches with explicit, scoped regional hole caps."""
from pathlib import Path
import sys,json,hashlib,subprocess,time,argparse
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'strategy'))
import signed_model as m
ap=argparse.ArgumentParser();ap.add_argument('--family',choices=['opposite-two','one-small-corner'],required=True);ap.add_argument('--seconds',type=int,default=180);ap.add_argument('--pair');args=ap.parse_args()
out=Path('/tmp/w10-180210011b6a-packing/families');out.mkdir(exist_ok=True)
if args.family=='opposite-two':
    groups=[m.QUADS[0],m.QUADS[1],m.QUADS[2]|m.CROSS,m.QUADS[3]];caps=[2,3,8,2];catalogs=[(0,2),(1,3),(3,2)]
else:
    # Overlapping counting regions are intentional. A two-hole NW corner can
    # leave thirteen holes elsewhere, so NW<=3/rest<=12 would lose real cases.
    groups=[m.BOARD,m.QUADS[0]];caps=[15,3];catalogs=[(0,3)]
tiles,hv,num,cs=m.baseline.exact_cover(groups,caps)
for q,cap in catalogs:
    flags=[];by={p:[] for p in m.QUADS[q]}
    for pat in m.patterns():
        if len(pat)>cap:continue
        num+=1;flags.append(num)
        hs={m.local(q,x) for x in pat}
        # This flag represents EXACTLY this hole set, including for a two-hole
        # pattern under a three-hole upper cap. Both implications are necessary.
        for p in sorted(m.QUADS[q]):
            cs.append([-num,hv[p] if p in hs else -hv[p]])
        for p in hs:by[p].append(num)
    cs.append(flags)
    for p in sorted(by):cs.append([-hv[p]]+by[p])
if args.pair:
    assert args.family=='opposite-two'
    pairs=list(map(int,args.pair.split(',')));assert len(pairs)==2
    ps=[p for p in m.patterns() if len(p)==2]
    for q,k in zip((0,3),pairs):
        hs={m.local(q,x) for x in ps[k]}
        cs += [[hv[p] if p in hs else -hv[p]] for p in sorted(m.QUADS[q])]
num=m.add_signed_stripes(cs,hv,num)
tag=args.family+(('-pair'+args.pair.replace(',','-')) if args.pair else '')
p=out/(tag+'.cnf')
with p.open('w') as f:
    f.write(f'p cnf {num} {len(cs)}\n')
    for c in cs:f.write(' '.join(map(str,c))+' 0\n')
meta={'family':args.family,'pair':args.pair,'groups':[len(g) for g in groups],'caps':caps,'variables':num,'clauses':len(cs),'placements':len(tiles),'cnf':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'catalog_scope':'at most cap; flag fixes complete hole set','striped':True}
print(meta,flush=True)
solver='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
cmd=[solver,'-t',str(args.seconds),'--seed=0',str(p)]
start=time.monotonic()
with (out/(tag+'.log')).open('w') as f:ret=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
meta.update(exit_code=ret.returncode,seconds=time.monotonic()-start,status={0:'UNKNOWN',10:'SAT',20:'UNSAT'}.get(ret.returncode,'ERROR'),command=cmd)
if ret.returncode==10:
    true={int(v) for l in (out/(tag+'.log')).read_text().splitlines() if l.startswith('v ') for v in l[2:].split() if int(v)>0}
    placed=[t for i,t in enumerate(tiles,1) if i in true];used=set()
    for t in placed:
        pts=m.baseline.cells(t);assert used.isdisjoint(pts);used|=pts
    assert all(len(g-used)<=c for g,c in zip(groups,caps));assert len(m.BOARD-used)<=15
    assert all((p not in used)==(v in true) for p,v in hv.items())
    meta.update(tile_count=len(placed),tiles=placed,holes=sorted(m.BOARD-used))
dest=ROOT/'family-results';dest.mkdir(exist_ok=True)
(dest/(tag+'.json')).write_text(json.dumps(meta,indent=2)+'\n')
print({k:v for k,v in meta.items() if k not in ('tiles','holes')},flush=True)
