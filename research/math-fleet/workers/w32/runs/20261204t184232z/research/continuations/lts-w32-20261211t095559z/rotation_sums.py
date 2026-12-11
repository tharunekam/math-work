"""Research only: dependent Gaussian orbit in pinned incidence embedding.
Run beside a copy of ../lts-w32-20261211t085632z/construct.py named base_construct.py.
"""
import itertools as it, math, json
from pathlib import Path
from collections import defaultdict
import base_construct as base
from base_construct import add,sub,mul,scale,conj,norm,prod,sumz,crt,root_small,small_split

def witness(q,Q0,k,aux):
    p=next(p for p in small_split(k+12,set(aux)) if p>2*k and Q0%p)
    r=root_small(p)
    gamma=(crt([1,pow(2,-1,p)],[Q0,p]),crt([0,-pow(2*r,-1,p)],[Q0,p]))
    assert (gamma[0]+r*gamma[1])%p==0 and (gamma[0]-r*gamma[1])%p==1
    G=norm(gamma)
    z=[scale(prod([gamma]*j+[conj(gamma)]*(k-1-j)),-1) for j in range(k)]
    assert len(set(z))==k and len({norm(t) for t in z})==1
    w=[((x+1)//q,y//q) for x,y in z]
    assert all((x+1)%Q0==y%Q0==0 for x,y in z)
    d=k//2; ix=list(it.combinations(range(k),d)); iy=list(it.combinations(range(k),d+1))
    A=[sumz(w[j] for j in I) for I in ix]; B=[sumz(w[j] for j in J) for J in iy]
    assert len(set(A))==len(A)==len(set(B))==len(B)
    c_to_label={}; corr_to_label={}; label_to_corr={}; local_counts=defaultdict(set)
    for I,a in zip(ix,A):
        for J,b in zip(iy,B):
            c=tuple(int(j in I)-int(j in J) for j in range(k))
            corr=tuple(sum(c[i]*c[i+h] for i in range(k-h)) for h in range(k))
            label=norm(add((1,0),scale(sub(a,b),q)))
            assert label==norm(sumz(scale(z[j],c[j]) for j in range(k)))
            assert corr_to_label.setdefault(corr,label)==label
            assert label_to_corr.setdefault(label,corr)==corr
            c_to_label[c]=label; local_counts[label].add(c)
    T=sum(math.comb(k,u)*math.comb(k-u,u+1) for u in range(d+1))
    assert len(c_to_label)==T
    cap=k*2**((k-1)//2)
    assert max(map(len,local_counts.values()))<=cap
    return dict(q=q,z=z,w=w,A=A,B=B,ix=ix,iy=iy,label=G**(k-1),local=len(label_to_corr),private_prime=p,gamma=gamma,orbit_norm=G,profiles=T,max_profile_fiber=max(map(len,local_counts.values())),factorization_cap=cap)

def run():
    original=base.witness; out=[]
    for R,S,b,k in [([5],[13],3,3),([5],[13],3,5),([5],[13],3,7),([5,17],[101,109],3,3)]:
        base.witness=witness
        result=base.construct(R,S,b,k)
        base.witness=original
        record={key:result[key] for key in ['R','S','b','k','n','palette','local_palette','gcd','radius2','Q','forward_min','reverse_min','global_max_fiber','local_shared_edges']}
        record['orbit']=[{key:w[key] for key in ['private_prime','gamma','orbit_norm','profiles','max_profile_fiber','factorization_cap']} for w in result['witness']]
        print(json.dumps(record),flush=True);out.append(result)
        Path(__file__).with_name('rotation-results.json').write_text(json.dumps(out,indent=2)+'\n')
    for k in [9,11]:
        w=witness(5,65,k,small_split(k,{5,13}))
        print('local-only',k,w['local'],w['profiles'],w['max_profile_fiber'],flush=True)
if __name__=='__main__':run()
