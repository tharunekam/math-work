"""Find and replay individual triangle hulls in the published complete 2,187-point auxiliary design."""
import contextlib
import io
import json
import runpy
from pathlib import Path
import numpy as np

data=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    aux=runpy.run_path(str(data/'verify-bose-hosts.py'),init_globals={'host_filename':'bose-hosts-25.json'})
D=aux['D']
size=3**7
coords=np.stack(np.unravel_index(np.arange(size),(3,)*7),axis=1).astype(np.int16)
powers=np.array([3**i for i in reversed(range(7))],dtype=np.int16)

def label(v):return int(np.array(v)@powers)

add=np.zeros((size,size),dtype=np.int16)
for column,p in enumerate(powers):
    z=coords[:,column]
    add+=p*((z[:,None]+z[None,:])%3)
neg=np.diagonal(add).copy()
diff=add[:,neg]
defect=np.zeros(size,dtype=np.int16)
for v,w in D.items():defect[label(v)]=label(w)
join=add[neg[add],defect[diff]]

def witness(a,b):
    points=[0,a,b];seen={0,a,b};program=[]
    for i,x in enumerate(points):
        for y in points[:i]:
            z=int(join[x,y])
            if z not in seen:
                seen.add(z);points.append(z);program.append((x,y,z))
                if len(points)==size:return points,program
    return points,program

if __name__=='__main__':
    import random
    rng=random.Random(460505)
    targets={}
    for attempt in range(60):
        a,b=rng.sample(range(1,size),2)
        if int(join[0,a])==b:continue
        hull,program=witness(a,b)
        n=len(hull)
        if n not in targets:
            targets[n]={'seed':[0,a,b],'size':n,'program':program}
        if size in targets and 9 in targets:break
    for item in targets.values():
        acc=set(item['seed'])
        for x,y,z in item['program']:
            assert x in acc and y in acc and z not in acc and int(join[x,y])==z
            acc.add(z)
        ids=list(acc)
        assert len(ids)==item['size'] and set(np.unique(join[np.ix_(ids,ids)]))==acc
    print(json.dumps({'host_count':len(aux['planes']),'hulls':targets},separators=(',',':')))
