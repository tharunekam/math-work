from rank1_cells import *
import run_cone
from pathlib import Path

def task(item,selected):
    h=tuple(item['h'])
    pool=menu(h); entries=[pool[i] for i in selected]
    vs=np.asarray([*basis,*(v for v,t,kind,rep in entries)],dtype=np.int64)
    constraints=[tuple(E[0]),*(tuple(E[k]-E[k-1]) for k in range(1,5))]
    for v,t,kind,rep in entries:
        constraints.extend([tuple(E[t]+v),tuple(E[t]-v)])
    A=np.asarray(sorted(set(constraints)),dtype=np.int64)
    roots=all_rays(A,h);roots=roots[np.all(roots@A.T>=0,axis=1)]
    assert len(roots) and np.all(roots.sum(axis=0)@A.T>0)
    gg={norm(v) for v in product((-1,0,1),repeat=5) if any(v)}
    for a,b in combinations(vs,2):gg.update((norm(a+b),norm(a-b)))
    # An external triple representation outside an already listed triple
    # class contradicts exact rank one. A full-only point admits no triples.
    for v,t,kind,rep in entries:
        for w in unsigned:
            if w in rep:continue
            for sg in (-1,1):
                row=norm(tuple(a+sg*b for a,b in zip(v,w)))
                if row!=h and any(row):gg.add(row)
    return vs,A,gg,roots
if __name__=='__main__':
 payload=json.loads((Path(__file__).resolve().parent/'rank1-cells.json').read_text())
 number=0
 for item in payload:
    for chosen in item['choices']:
        ok=run_cone.run(number,*task(item,chosen))
        if not ok:sys.exit(1)
        number+=1
 print('complete',number,flush=True)
