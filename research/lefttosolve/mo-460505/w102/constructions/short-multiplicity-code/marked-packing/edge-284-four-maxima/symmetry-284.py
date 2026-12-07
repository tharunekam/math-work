from pathlib import Path
from itertools import permutations, product
import numpy as np
import json,runpy
from collections import defaultdict,Counter

g=runpy.run_path('canonical-284.py')
D,pw,rep,gauss=g['D'],np.array(g['pw']),g['rep'],g['gauss']
X=json.load(open('rank6-canonical-284.json'))
Y=json.load(open('line-lift-284.json'))['rows']
blocks=json.load(open('templates-284.json'))[4]['blocks']
lookup={tuple(b[:2]):b for b in blocks}
perms=[]
for perm in permutations(range(3)):
    image=(*perm,3)
    for flips in product((0,1),repeat=3):
        P=[None]*17
        P[:4]=image
        P[16]=16
        for b in blocks:
            dest=lookup[tuple(sorted((image[b[0]],image[b[1]])))]
            arr=dest[2:]
            if b[1]==3 and flips[b[0]]:arr=arr[::-1]
            P[b[2]]=arr[0];P[b[3]]=arr[1]
        assert sorted(P)==list(range(17))
        perms.append(P)
signs=np.array([(1,*v) for v in product((1,2),repeat=5)])
def lexmin(a):
    order=np.lexsort(a.T[::-1]);best=a[order[0]]
    return best,np.where(np.all(a==best,axis=1))[0]

classes=defaultdict(Counter)
for src,y in zip(X,Y):
    if not y:continue
    pts=np.array(src['points'])
    win=None;maps=[]
    for P in perms:
        A=D[pts[P]]
        ids=gauss(A.T)[1]
        assert len(ids)==6
        inv=gauss(np.hstack((A[ids],np.eye(6,dtype=int))))[0][:,6:]
        relative=A@inv%3
        allpts=rep[(relative[None,:,:]*signs[:,None,:]%3)@pw]
        b,inds=lexmin(allpts);bid=tuple(b.tolist())
        if win is not None and win<bid:continue
        if win!=bid:win=bid;maps=[]
        for j in inds:maps.append(inv*signs[j][None,:]%3)
    indices=np.array(y)
    equivalent=[]
    for U in maps:
       lut=rep[(D@U%3)@pw]
       equivalent.append(np.sort(lut[indices],axis=1))
    keys=np.array(equivalent)
    order=np.lexsort((keys[:,:,1],keys[:,:,0]),axis=0)
    reduced=keys[order[0],np.arange(len(y))]
    classes[win].update(map(tuple,reduced.tolist()))
p=Path('symmetry-284.json')
p.write_text(json.dumps([dict(core=k,pairs=[[*a,n] for a,n in sorted(v.items())]) for k,v in sorted(classes.items())])+'\n')
print('configurations',sum(sum(c.values()) for c in classes.values()),'cores',len(classes),'K orbits',sum(len(c) for c in classes.values()),'multiplicities',Counter(n for c in classes.values() for n in c.values()))
