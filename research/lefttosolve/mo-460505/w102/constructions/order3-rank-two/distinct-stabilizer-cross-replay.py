import itertools as it
import numpy as np
V=np.array(list(it.product(range(3),repeat=6)),dtype=np.int8)[:,::-1]
W=V[:243,:5]; w=3**np.arange(5)
G=(W+W[:,[0,0,1,3,3]]*np.array([0,1,1,0,1]))%3
G=G@w
orbits=[]; seen=set()
for x in range(243):
    if not (W[x,0] or W[x,3]) or x in seen: continue
    o=(x,int(G[x]),int(G[G[x]]))
    assert len(set(o))==3 and G[o[-1]]==x
    orbits.append(o); seen.update(o)
assert len(orbits)==72
C=np.array(list(it.combinations(range(72),3))); assert len(C)==59640
reps=[(1,4,16,27,108,432,28,112,448),(1,4,16,27,108,432,57,228,642),(1,4,16,27,108,432,60,240,636),(1,4,16,27,108,432,68,236,647),(1,4,16,27,108,432,88,343,589),(1,4,16,27,108,432,91,337,592),(1,4,16,27,108,432,149,317,485),(1,4,16,82,328,583,83,332,590)]
sub=((W[:,None,:]-W[None,:,:])%3)@w
neg=(-W%3)@w; proj=W[:,[0,1,3,4]]; ii,jj=np.triu_indices(9,1)
for i,K in enumerate(reps):
    for a,b in [(1,0),(0,1),(1,1),(1,2)]:
        c,d=(1,0) if a else (0,1)
        v=V[list(K)]
        A=np.column_stack(((b*v[:,:3]-a*v[:,3:])%3,(c*v[:,:3]+d*v[:,3:])%3))[:,:5]@w
        assert len(set(map(tuple,proj[A])))==9
        counts=np.array([np.bincount(sub[A[:,None],list(o)].ravel(),minlength=243) for o in orbits],dtype=np.int8)
        hist=[0]*4
        for chunk in np.array_split(C,12):
            z=counts[chunk].sum(axis=1); mask=np.all((z==0)|(z==1)|(z==3),axis=1)
            for row in chunk[mask]:
                hist[0]+=1; B=np.array([p for r in row for p in orbits[r]])
                if len(set(map(tuple,proj[B])))!=9: continue
                hist[1]+=1
                shifts=sub[A[:,None],B]
                if any(not np.any(proj[A[np.where(shifts==h)[0]]].sum(axis=0)%3) for h in np.flatnonzero(np.bincount(shifts.ravel(),minlength=243)==3)): continue
                hist[2]+=1
                D=sub[B[ii],B[jj]]
                if np.bincount(np.minimum(D,neg[D])).max()>3: continue
                hist[3]+=1
        print(i,a,b,*hist,flush=True)
        if i in (4,5): assert hist[-1]==0
        if i==7 and (a,b)!=(1,0): assert hist[-1]==0
