"""Balanced exact cardinality counters and conditional catalogs for all corners.

Each corner either has >=4 holes or equals one of the independently certified
662 patterns. This is a necessary condition for every physical packing.
All large output goes to an isolated temporary directory.
"""
from pathlib import Path
import argparse, hashlib, json, random, subprocess, sys, time
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'strategy'))
import signed_model as m

class Totalizer:
    def __init__(self,num,clauses,cap=16):
        self.n=num;self.cs=clauses;self.cap=cap;self.nodes=[]
    def merge(self,a,b):
        if not a:return b
        if not b:return a
        n=min(self.cap,len(a)+len(b))
        c=list(range(self.n+1,self.n+n+1));self.n+=n
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if 1<=i+j<=n:
                    self.cs.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[c[i+j-1]])
                if i+j+1<=n:
                    self.cs.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-c[i+j]])
        self.cs.extend([[-c[i],c[i-1]] for i in range(1,n)])
        self.nodes.append((a,b,c))
        return c
    def count(self,lits):
        if len(lits)<=1:return lits
        k=len(lits)//2
        return self.merge(self.count(lits[:k]),self.count(lits[k:]))

def validate_merge():
    checks=0
    for an in range(1,7):
      for bn in range(1,7):
        cs=[];t=Totalizer(an+bn,cs,cap=8)
        a=list(range(1,an+1));b=list(range(an+1,an+bn+1));c=t.merge(a,b)
        for ac in range(an+1):
          for bc in range(bn+1):
            for cc in range(len(c)+1):
                values={v:i<k for vs,k in ((a,ac),(b,bc),(c,cc)) for i,v in enumerate(vs)}
                sat=all(any(values[abs(x)]==(x>0) for x in cl) for cl in cs)
                assert sat==(cc==min(ac+bc,8)),(an,bn,ac,bc,cc)
                checks+=1
    return checks

def build(exact15=False,prior_bounds=False,macro_cubes=False):
    tiles,hv,num,cs=m.baseline.exact_cover([m.BOARD],[1225])
    t=Totalizer(num,cs)
    qs=[t.count([hv[p] for p in sorted(q)]) for q in m.QUADS]
    cross=t.count([hv[p] for p in sorted(m.CROSS)])
    north=t.merge(qs[0],qs[1]);south=t.merge(qs[2],qs[3])
    corners=t.merge(north,south);total=t.merge(corners,cross)
    cs.append([-total[15]])
    if exact15:cs.append([total[14]])
    if prior_bounds:
        cs.extend([[q[1]] for q in qs])
        cs.extend([[qs[a][2],qs[b][2]] for a,b in [(0,1),(0,2),(1,3),(2,3)]])
        cs.append([corners[11]]);cs.append([-cross[3]])
    flags_by=[]
    for q in range(4):
        flags=[];by={p:[] for p in m.QUADS[q]}
        for pat in m.patterns():
            t.n+=1;f=t.n;flags.append(f)
            for h in pat:
                p=m.local(q,h);cs.append([-f,hv[p]]);by[p].append(f)
            # The selected pattern has at most exactly its cardinality. Its
            # listed occupied holes then force equality, including two-hole
            # patterns in a region that could otherwise have three holes.
            cs.append([-f,-qs[q][len(pat)]])
        cs.append([qs[q][3]]+flags)
        # Redundant support clauses are useful for propagation. Under <4
        # holes, every actual hole belongs to the selected exact pattern.
        for p in sorted(by):cs.append([qs[q][3],-hv[p]]+by[p])
        flags_by.append(flags)
    # Every <=15-hole board can be rotated to place a <=3-hole corner at NW.
    cs.append([-qs[0][3]])
    # Main-diagonal reflection then normalizes its exact hole pattern.
    ps=m.patterns();reps=[];cubes=[]
    if macro_cubes:
        macro=json.loads((ROOT/'source-audit/corner-macrofamilies.json').read_text())['macros']
        for name in ['A','B','C']:
            inds=macro[name]['representative_indices'];fs=[flags_by[0][i] for i in inds]
            reps.extend(fs);t.n+=1;activation=t.n;cubes.append(activation)
            cs.append([-activation]+fs)
            if name in ['A','B']:
                core={(2,3),(3,0)} if name=='A' else {(0,0),(0,2)}
                for p in core:cs.append([-activation,hv[p]])
            else:
                support={tuple(p) for p in macro[name]['allowed_hole_coordinates']}
                for p in m.QUADS[0]-support:cs.append([-activation,-hv[p]])
        cs.append(cubes)
    else:
        for i,pat in enumerate(ps):
            other=sorted(64*(x%64)+x//64 for x in pat)
            if tuple(pat)<tuple(other):reps.append(flags_by[0][i])
    assert len(reps)==331
    cs.append(reps)
    num=m.add_signed_stripes(cs,hv,t.n)
    return tiles,hv,num,cs,flags_by,reps,qs,(cubes or reps)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--seconds',type=int,default=300);ap.add_argument('--incremental',action='store_true');ap.add_argument('--conflicts',type=int,default=20000);ap.add_argument('--exact15',action='store_true');ap.add_argument('--prior-bounds',action='store_true');ap.add_argument('--macro-cubes',action='store_true');args=ap.parse_args()
    checks=validate_merge();tiles,hv,num,cs,flags,reps,qs,cubes=build(args.exact15,args.prior_bounds,args.macro_cubes)
    out=Path('/tmp/w10-180210011b6a-packing/totalizer');out.mkdir(exist_ok=True)
    tag='v2'+('-exact15' if args.exact15 else '')+('-prior' if args.prior_bounds else '')+('-macros' if args.macro_cubes else '')+('-incremental' if args.incremental else '')
    p=out/(tag+('.inccnf' if args.incremental else '.cnf'))
    with p.open('w') as f:
        f.write('p inccnf\n' if args.incremental else f'p cnf {num} {len(cs)}\n')
        for cl in cs:f.write(' '.join(map(str,cl))+' 0\n')
        if args.incremental:
            for x in cubes:f.write(f'a {x} 0\n')
    meta={'variables':num,'clauses':len(cs),'catalogs':4,'representative_patterns':len(reps),'cubes':cubes,'merge_truth_assignments_checked':checks,'input_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'input':str(p),'incremental':args.incremental,'exact15_normalization':args.exact15,'prior_geometric_bounds':args.prior_bounds,'macro_cubes':args.macro_cubes,'flags':flags,'quadrant_count_bits':qs,'missing_theorem':'UNSAT of full normalized model; no whole-root proof claimed'}
    dest=ROOT/'totalizer-results'/tag;dest.mkdir(parents=True,exist_ok=True)
    (dest/'input.json').write_text(json.dumps(meta,indent=2)+'\n')
    print({k:v for k,v in meta.items() if k not in ['flags','quadrant_count_bits','cubes']}|{'cube_count':len(cubes)},flush=True)
    solver='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
    cmd=[solver,'-t',str(args.seconds),'--seed=0','-v',str(p)]
    if args.incremental:cmd[1:1]=['-c',str(args.conflicts)]
    start=time.monotonic()
    with (out/(tag+'.log')).open('w') as f:ret=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
    result={'exit_code':ret.returncode,'seconds':time.monotonic()-start,'status':{0:'UNKNOWN',10:'SAT',20:'UNSAT'}.get(ret.returncode,'ERROR'),'command':cmd,'input_sha256':meta['input_sha256']}
    if ret.returncode==10:
        true={int(x) for l in (out/(tag+'.log')).read_text().splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
        placed=[t for i,t in enumerate(tiles,1) if i in true];used=set()
        for t in placed:
            pts=m.baseline.cells(t);assert used.isdisjoint(pts);used|=pts
        assert len(m.BOARD-used)<=15
        result.update(tile_count=len(placed),tiles=placed,holes=sorted(m.BOARD-used))
    (dest/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k not in ['tiles','holes']},flush=True)

if __name__=='__main__':main()
