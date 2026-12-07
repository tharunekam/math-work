"""Build explicit ternary projectivities transitive on all choices of three maxima."""
import itertools,json
from pathlib import Path
import numpy as np

ROOT=Path(__file__).resolve().parent
J=json.loads((ROOT/'golay-support.json').read_bytes());cols=np.array(J['projective_ray_vectors'],dtype=int).T

def inverse(b):
    n=len(b);a=np.column_stack((b.copy(),np.eye(n,dtype=int)))%3
    for i in range(n):
        piv=next((j for j in range(i,n) if a[j,i]),None)
        if piv is None:return None
        a[[piv,i]]=a[[i,piv]];a[i]=(a[i]*a[i,i])%3
        for j in range(n):
            if j!=i: a[j]=(a[j]-a[j,i]*a[i])%3
    return a[:,n:]

def ray(x):
    v=tuple(int(a%3) for a in x);return min(v,tuple((-a)%3 for a in v))

def main():
    target=np.array(J['systematic_conference'])%3
    reference=None;reference_inv=None;perm_list=[];mat_list=[];point_ids=list(range(12));rmap={ray(c):i for i,c in enumerate(cols.T)}
    chosen={(0,1,2)}
    for ids in itertools.combinations(point_ids,6):
        normal=inverse(cols[:,ids]);
        if normal is None:continue
        other=[i for i in point_ids if i not in ids];a=normal@cols[:,other]%3
        paired=[int(np.where(row==0)[0][0]) for row in a];a=a[:,paired]
        signs=np.array([1,*a[1:,0]],dtype=int);a=(signs[:,None]*a)%3
        a=(a*np.array([1,*a[0,1:]],dtype=int)[None,:])%3
        for tail in itertools.permutations(range(1,6)):
            order=[0,*tail]
            if np.array_equal(a[np.ix_(order,order)],target):break
        else: raise AssertionError('conference types diverged')
        transformation=(signs[:,None]*normal)[order]%3
        if reference is None:reference=transformation;reference_inv=inverse(reference)
        g=inverse(transformation)@reference%3
        perm=tuple(rmap[ray(g@cols[:,i])] for i in point_ids);assert len(set(perm))==12
        new={tuple(sorted(perm[i] for i in t)) for t in chosen}
        if not new<=chosen:
            mat_list.append(g.tolist());perm_list.append(perm);front=set(chosen)
            while front:
                nxt={tuple(sorted(h[i] for i in t)) for h in perm_list for t in front}-chosen;chosen.update(nxt);front=nxt
        if len(chosen)==220:break
    assert len(chosen)==220 and len(perm_list)==len(mat_list)
    data={'initial_maxima':[0,1,2],'accessible_three_sets':len(chosen),'matrices_mod_3':mat_list,'induced_permutations':perm_list};(ROOT/'three-maxima-orbit.json').write_text(json.dumps(data,separators=(',',':'))+'\n');print(len(mat_list),'explicit projective generators,',len(chosen),'triples')

if __name__=='__main__':main()
