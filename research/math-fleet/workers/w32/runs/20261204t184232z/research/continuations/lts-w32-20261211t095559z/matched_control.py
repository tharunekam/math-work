"""Same-step-radius and same-target-prime controls; endpoint radii may differ."""
import itertools as it, math,json
from pathlib import Path
import base_construct as base
import rotation_sums as dep
from base_construct import add,sub,mul,scale,conj,norm,prod,sumz,crt,root_small,small_split

def golomb(k):
    ee=[0];gaps=set()
    while len(ee)<k:
        t=ee[-1]+1
        while any(t-e in gaps for e in ee):t+=1
        gaps.update(t-e for e in ee);ee.append(t)
    assert len(gaps)==math.comb(k,2)
    return ee

def witness_for(exponents,L):
    def witness(q,Q0,k,aux):
        prior=dep.witness(q,Q0,k,aux);gamma=prior['gamma'];G=norm(gamma)
        z=[scale(prod([gamma]*j+[conj(gamma)]*(L-j)),-1) for j in exponents]
        assert all(norm(t)==G**L for t in z) and all((x+1)%Q0==y%Q0==0 for x,y in z)
        w=[((x+1)//q,y//q) for x,y in z];d=k//2;I=prior['ix'];J=prior['iy']
        A=[sumz(w[i] for i in T) for T in I];B=[sumz(w[i] for i in T) for T in J]
        assert len(set(A))==len(A)==len(set(B))==len(B)
        labels=set();cv={};vc={}
        for i,X in enumerate(I):
            for j,Y in enumerate(J):
                c=[0]*(L+1)
                for idx in X:c[exponents[idx]]+=1
                for idx in Y:c[exponents[idx]]-=1
                corr=tuple(sum(c[i]*c[i+h] for i in range(L+1-h)) for h in range(L+1));s=norm(add((1,0),scale(sub(A[i],B[j]),q)))
                assert cv.setdefault(corr,s)==s and vc.setdefault(s,corr)==corr
                if set(X)<=set(Y):assert s==G**L
                labels.add(s)
        return dict(q=q,z=z,w=w,A=A,B=B,ix=I,iy=J,label=G**L,local=len(labels),gamma=gamma,orbit_norm=G,private_prime=prior['private_prime'],exponents=exponents,L=L)
    return witness

out=[];orig_witness=base.witness;orig_buffers=base.buffers
for k in [3,5,7]:
    R=[5];S=[13];b=3;Q0=65;rs=[5,13];N=math.comb(k,k//2);m=2**(len(R)+len(S)+b);L0=1+2*N*b+m*N*N;aux=small_split(k,set(R+S))
    ee=golomb(k);L=ee[-1];masks=[list(range(k)),ee]
    both=[[witness_for(mask,L)(q,Q0,k,aux) for q in rs] for mask in masks]
    cap=max(q*(3+Q0*L0+sum(abs(x)+abs(y) for x,y in w['w'])) for ww in both for q,w in zip(rs,ww))
    lower=1<<((2*cap.bit_length()+b-1)//b)
    buf=orig_buffers(b,max(lower,L0,max(R+S+aux)))
    base.buffers=lambda b,lower:buf
    res=[]
    for mask in masks:
        base.witness=witness_for(mask,L)
        r=base.construct(R,S,b,k);assert r['buffer_certificates']==buf and r['radius2']<=r['Q']**2*cap**2
        res.append(r)
    a,c=res;assert a['Q']==c['Q'] and a['witness'][0]['label']==c['witness'][0]['label']
    assert c['local_palette']==[1+sum(math.comb(k,u)*math.comb(k-u,u+1) for u in range(1,k//2+1))]*2
    print(dict(k=k,n=a['n'],exponents=ee,AP=a['palette'],Sidon=c['palette'],local_AP=a['local_palette'],local_Sidon=c['local_palette'],same_Q=True,same_step_radius=True,raw_radius_ratio=(a['radius2']/c['radius2'])**.5,gcds=[a['gcd'],c['gcd']]),flush=True)
    out.extend(res);Path(__file__).with_name('matched-results.json').write_text(json.dumps(out,indent=2)+'\n')
base.witness=orig_witness;base.buffers=orig_buffers
