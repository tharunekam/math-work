"""Construct the affine family allowed by a pair of medium pencils, with exact geometric non-collision constraints."""
import itertools,json
import numpy as np
from pathlib import Path
from itertools import combinations,product
from check_medium_quotients import code,vec,sm,total
from check_five_pencils import ray,pts
ROOT=Path(__file__).resolve().parent
C=json.loads((ROOT/'golay-support.json').read_bytes())['projective_ray_numbers']
def build(s,perm=(0,1,2), maxpencils=(), complete_secants=False,only_hosts=None):
    # labels 0..13 denote original H marks, 14 denotes the pivot, 15..37 the exterior marks.
    T=pts(s['T']);B=s['medium'];P=[s['B_pairs'][j] for j in perm];h=[*C,13,B];N=3*len(T);z=14
    to_ext=lambda bs:[15+T.index(x)for x in pts(bs)]
    def M(rows):return np.asarray(rows,dtype=np.int16)
    points=M([np.zeros((7,N+1),dtype=np.int16) for i in range(38)])
    for i,hv in enumerate(h):points[i,:6,-1]=[(hv//3**k)%3 for k in range(6)]
    points[z,-1,-1]=1
    for j,t in enumerate(T):
        points[15+j,3:6,-1]=vec(t);points[15+j,6,-1]=1
        points[15+j,0:3,3*j:3*j+3]=np.eye(3,dtype=np.int16)
    hblocks=[[0,1,2,12]]
    for b in s['A_triples']:hblocks.append([12,*to_ext(b)])
    for b in s['B_triples']:hblocks.append([13,*to_ext(b)])
    hblocks.append([12,13,*to_ext(s['AB_pair'])])
    for m,b in enumerate(P):hblocks.append([m,13,*to_ext(b)])
    for m,pencil in maxpencils:
        hblocks.append([m,*to_ext(pencil[0])])
        for j,b in enumerate(pencil[1:10]):hblocks.append([m,j+3,*to_ext(b)])
    if only_hosts is not None:hblocks=[hblocks[i] for i in only_hosts]
    # Derive all linear equations by projecting a four-set to its last four coordinates.
    # In the medium-only input, the pencil formulas characterize the exact permitted column space.
    equations=[]
    for group in hblocks[1:]:
        ext=[j for j in group if j>=15];inside=[j for j in group if j<15]
        if len(ext)==3:
            f=sum((points[j] for j in ext))
            if inside[0]==13:
                q=code(f[3:6,-1]%3);sg=1 if B//27==q else -1;assert ray(q)==ray(B//27)
                equations.extend((f-sg*points[13])[:3]);continue
            f=f[:3];center=h[inside[0]]
        else:
            l,r=ext;f=points[r]-points[l];q=code(f[3:6,-1]%3)
            i,k=inside;assert k==13 or k in range(3,12)
            sg=1 if q==h[k]//27 else -1;assert ray(q)==ray(h[k]//27)
            f=(f-sg*points[k])[:3];center=h[i]
        cc=vec(center%27);p=next(j for j,c in enumerate(cc)if c)
        equations.extend((cc[p]*f[j]-cc[j]*f[p])for j in range(3)if j!=p)
    A=M(equations)%3;i=0;piv=[]
    for j in range(N):
        nz=np.flatnonzero(A[i:,j])
        if not len(nz):continue
        k=i+nz[0];A[[i,k]]=A[[k,i]];A[i]=A[i]*A[i,j]%3;col=A[:,j].copy();col[i]=0;A=(A-col[:,None]*A[i])%3;piv.append(j);i+=1
    if np.any(A[i:]):return None
    free=[n for n in range(N+1)if n not in piv]
    pts_red=((points-points[:,:,piv]@A[:i])%3)[:,:,free]
    n=len(free)-1;diag=set()
    def exclude(L):
        # Only a bound on coincidences of rays with identical projected last four coordinates is necessary.
        for sign in [1,2]:
            X=(L[0]-sign*L[1])%3
            if np.any(X[3:7,-1]):continue
            if np.any(X[3:7,:-1]):raise ValueError('unexpected variable quotient')
            rows=X[:3];found={}
            for r in rows:
                if not any(r):continue
                j=next((k for k,v in enumerate(r)if v),None)
                r=r*r[j]%3;found[r.tobytes()]=r
            if not found:raise ValueError('all assignments have a forbidden equality')
            if any(not np.any(r[:-1])for r in found.values()):continue
            diag.add(tuple(tuple(int(v) for v in r) for k,r in sorted(found.items())))
    # The 38 labelled points have no collinear triple. Distinctness follows already from the quotient and the fixed cap in H.
    for a,b,c in combinations(range(len(pts_red)),3):
        for sg in (1,2):exclude([pts_red[a]+sg*pts_red[b],pts_red[c]])
    F=[k for k in product(range(3),repeat=3)if any(k) and next(v for v in k if v)==1]
    def span(block,common):
        if common is not None:key=[common,*[p for p in block if p!=common][:2]]
        else:key=block[:3]
        vs=pts_red[key]
        return [(k,sum(x*v for x,v in zip(k,vs))) for k in F]
    for a,b in combinations(hblocks,2):
        ov=set(a)&set(b);assert len(ov)<=1
        common=next(iter(ov)) if ov else None
        for ka,v in span(a,common):
            for kb,w in span(b,common):
                if common is not None and ka==kb==(1,0,0):continue
                exclude([v,w])
    # Each plane has exactly its four named short points.
    for b in hblocks:
        for k,v in span(b,None):
            for i,q in enumerate(pts_red):
                if i not in b:exclude([v,q])
    if complete_secants:
        # The pivot meets every other short; each maximum already meets all 36 other
        # positives on nonpivot hosts. Test both ordinary points of every forced secant.
        compulsory={}
        for i,j in combinations(range(38),2):
            if i not in (0,1,2,14) and j!=14:continue
            compulsory[(i,j)]=[pts_red[i]+sg*pts_red[j] for sg in [1,2]]
        for (i,j),oth in compulsory.items():
            for b in hblocks:
                if i in b and j in b:continue
                for _,v in span(b,None):
                    for w in oth:exclude([v,w])
        def center(edge):return 14 if 14 in edge else min(edge)
        for (a,ap),(b,bp) in combinations(compulsory.items(),2):
            if center(a)==center(b) or set(a+b)<={0,1,2,12}:continue
            for v in ap:
                for w in bp:exclude([v,w])
    return {'seed_medium':B,'t':T,'blocks':hblocks,'free':free,'pts':pts_red.tolist(),'constraints':sorted(diag)}
if __name__=='__main__':
    import sys
    i=int(sys.argv[1]);s=json.load(open(ROOT/'medium-seeds.json'))[i];out=build(s,complete_secants=len(sys.argv)>2)
    assert out
    json.dump(out,open('/dev/shm/golay-partial-check.json','w'),separators=(',',':'));r=out['constraints'];print(i,len(out['free'])-1,len(r))
    with open('/dev/shm/golay-partial-check.txt','w') as w:
        print(len(out['free'])-1,len(r),file=w)
        for cond in r:print(len(cond),*[''.join(map(str,row))for row in cond],file=w)
