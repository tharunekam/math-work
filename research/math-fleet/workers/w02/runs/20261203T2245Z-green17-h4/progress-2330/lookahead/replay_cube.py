"""Certify a partial H4 subtree using the original 21,602 clause IDs."""
from pathlib import Path
from collections import Counter
import json,subprocess,sys
root=Path(__file__).resolve().parent
cadical='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
base=[tuple(map(int,line.split()[:-1])) for line in (root.parent/'certificate/h4.cnf').read_text().splitlines()[1:]]
def writecnf(dst,parts):
    dst.write_text(f'p cnf 278 {len(parts)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in parts))
def run(cube,name):
    path=root/name
    path.mkdir(exist_ok=True)
    writecnf(path/'input.cnf',base+[(x,) for x in cube])
    with (path/'solver.log').open('w') as f:
        p=subprocess.run([cadical,'--plain','--lrat','--no-binary','-t','2',str(path/'input.cnf'),str(path/'untrimmed.lrat')],stdout=f)
    if p.returncode!=20: return None
    cdata={}
    for l in (path/'untrimmed.lrat').read_text().splitlines():
        h,*rest=l.split()
        if rest[0]=='d': continue
        rest=list(map(int,rest)); i=rest.index(0)
        cdata[int(h)]=(rest[:i],rest[i+1:-1])
        assert all(r>0 for r in rest[i+1:-1])
    end=max(h for h,(c,rs) in cdata.items() if not c)
    deps={end}
    for h,(c,rs) in reversed(list(cdata.items())):
        if h in deps: deps.update(rs)
    n=len(base)
    assumptions=[(h-n-1,cube[h-n-1]) for h in range(n+1,n+len(cube)+1) if h in deps]
    guards=[-x for i,x in assumptions]
    # Lift the assumptions used in the backward slice onto all its derived clauses.
    # For each derived clause the negation of those guards fixes every assumption.
    # Replay can skip hints satisfied/redundant after guards. Keep only unit and conflict hints.
    lifted={i+1:tuple(c) for i,c in enumerate(base)}
    remap={i:i for i in lifted}
    out=[]
    for h,(c,rs) in cdata.items():
        if h not in deps: continue
        newc=list(dict.fromkeys(guards+c))
        if any(-l in newc for l in newc):
            # Tautologies never serve as a unit or conflict reason.
            remap[h]=None
            continue
        vals={abs(l):l<0 for l in newc}
        conflict=False
        used=[]
        for r in rs:
            if n<r<=n+len(cube): continue
            rid=remap[r]
            if rid is None: continue
            q=lifted[rid]
            if any(vals.get(abs(l))==(l>0) for l in q): continue
            openl=[l for l in q if abs(l) not in vals]
            assert len(openl)<=1
            used.append(rid)
            if not openl:
                conflict=True; break
            l=openl[0]; vals[abs(l)]=l>0
        assert conflict,(h,c)
        hid=len(lifted)+1
        lifted[hid]=newc
        remap[h]=hid
        out.append(f"{hid} "+' '.join(map(str,newc))+' 0 '+' '.join(map(str,used))+' 0\n')
    (path/'lifted.lrat').write_text(''.join(out))
    assert lifted[remap[end]]==guards
    rec={'initial_split_cube':cube,'minimized_cube':[-x for x in guards],
         'target_entailed_clause':guards,'size':len(out),'clause_id':remap[end],
         'certificate_bytes':(path/'lifted.lrat').stat().st_size,'entailed_empty':not guards,
         'original_formula':'../certificate/h4.cnf'}
    (path/'replay.json').write_text(json.dumps(rec,indent=2)+'\n')
    return rec
if __name__=='__main__':
    entries=[list(map(int,r.split())) for r in (root/'sample-cubes.txt').read_text().splitlines()]
    witness=max(entries,key=lambda e:e[0])
    result=run(witness[1:],'subtree')
    print(json.dumps(result))
