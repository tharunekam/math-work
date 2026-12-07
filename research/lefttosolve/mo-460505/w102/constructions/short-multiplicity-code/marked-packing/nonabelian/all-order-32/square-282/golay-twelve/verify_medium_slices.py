"""Recompute section capacities by independently assembling point and pair coordinates of every affine cut."""
import itertools,json
from pathlib import Path
import numpy as np
from check_medium_quotients import vec,code,bits,total
from check_five_pencils import ray,pts
ROOT=Path(__file__).resolve().parent
def run(filename):
    allboards=np.loadtxt(filename,dtype=np.int64)
    normals=[j for j in range(1,27) if ray(j)==j]
    cases=json.load(open(ROOT/'two-medium-quotient.json'))['cases']
    records=[]
    for i in sorted(set(allboards[:,0])):
        bank=allboards[allboards[:,0]==i];T=pts(bank[0,1]);B=bank[:,2:];n=len(B);surv=np.ones((n,13),dtype=bool)
        for ni,h in enumerate(normals):
            def f(q):return sum(u*v for u,v in zip(vec(h),vec(q)))%3
            for c in [0,1,2]:
                t=tuple(v for v in T if f(v)==c);S=bits(t);m=len(t);pairs={v:k for k,v in enumerate(itertools.combinations(t,2))}
                def edges(xs):return sum(1<<pairs[tuple(sorted(a))] for a in itertools.combinations(xs,2))
                values,ix=np.unique(B&S,return_inverse=True)
                masks=np.asarray([edges(pts(int(k)))for k in values],dtype=np.int64)[ix.reshape(B.shape)]
                blocked=np.bitwise_or.reduce(masks,axis=1);needed=1+np.count_nonzero((B&S)==B,axis=1)
                occupied=np.asarray([int(v).bit_count()for v in values])[ix.reshape(B.shape)[:,8:11]];left=m-occupied
                known3=(m-3+int(f(1)==0)+4*int(c==0))-needed
                variables=np.unique(blocked,return_inverse=True);small,rev=variables
                capmax=np.zeros(len(small),dtype=int)
                if c:
                    caps=[edges(p) for p in itertools.combinations(t,4)if not any(total(s)==(0,0,0) for s in itertools.combinations(p,3))]
                    # Cap sets of size four in AG(2,3) are precisely parallelograms.
                    for ai,a in enumerate(caps):
                        capmax=np.maximum(capmax,((small&a)==0).astype(int))
                        for bi,b in enumerate(caps[:ai]):
                            if b&a:continue
                            capmax=np.maximum(capmax,2*((small&(a|b))==0))
                            if m==9:
                                for d in caps[:bi]:
                                    if not d&(a|b):capmax=np.maximum(capmax,3*((small&(a|b|d))==0))
                rcap=capmax[rev]
                lines=[(bits(p),edges(p))for p in itertools.combinations(t,3)if total(p)==(0,0,0)]
                # Check all 3! point/line assignments by bipartite Hall inequalities.
                avail=[]
                for b,e in lines:
                    possible=(blocked&e)==0
                    s=(((B[:,8:11]&b)==0)&possible[:,None]).astype(np.int16)@np.array([1,2,4]);avail.append(s)
                mx=np.zeros(n,dtype=int)
                if avail:
                    am=np.array(avail)
                    for want in range(1,8):
                        ok=np.ones(n,dtype=bool)
                        for subset in range(1,8):
                            if subset&want==subset:ok &= np.count_nonzero(am&subset,axis=0)>=subset.bit_count()
                        mx=np.maximum(mx,want.bit_count()*ok)
                for j in [0,3]:
                    delta=known3+j//3
                    low=np.maximum(0,(left-(10-j)+1)//2).sum(axis=1)
                    high=rcap+(mx if j==0 else np.minimum(j+1,left//2).sum(axis=1))
                    acceptable=(low<=delta) if not c else ((low<=delta)&(delta<=high))
                    which=[a for a in range(13)if (a==ni)==(j==0)]
                    surv[:,which]&=acceptable[:,None]
        v=surv.sum(axis=0).tolist();records.append([int(i),n,*v]);print('case',i,'complete',flush=True)
    orig=[list(map(int,l.split()))for l in open(ROOT/'medium-slice-counts.txt')]
    assert records==orig
    def numerator(typ):
        chosen=[i for i,k in enumerate(normals) if (vec(k)[0]==0)==typ]
        n=sum(cases[row[0]]['orbit_size']*sum(row[2+i]for i in chosen)for row in records)
        assert n%len(chosen)==0
        return n//len(chosen)
    return {'hole_indices_and_finite_counts':records,'normals':normals,'B_projects_to_light_direction':numerator(False),'B_projects_to_missing_line':numerator(True)}
if __name__=='__main__':
    import sys
    o=run(sys.argv[1]);(ROOT/'verified-medium-slices.json').write_text(json.dumps(o,separators=(',',':'))+'\n');print(o)
