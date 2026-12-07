"""Enumerate every pointwise-compatible sharp endpoint table and check an exact separating inequality."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import numpy as np
from verify_deficient_cover import read,PINS
from verify_strict_joins import adjacent
D=Path(__file__).resolve().parent
def audit():
    packet=json.loads((D/sys.argv[1]).read_bytes());flag=packet['flag']
    src=read(f'sharp-joins-{flag}.json',PINS[flag]);sharp=src['sharp'];V=np.array(src['extremeRays'],np.int64);S=V.sum(axis=1);sites=src['sites']
    A=np.array([[int(adjacent(i,j))for i in sites]for j in sites]);masks=np.arange(1<<len(sites));nbits=(masks[:,None]>>np.arange(len(sites)))&1
    def endpoints(i):
        v=V[i];z=2*nbits*v;rem=S[i]-z.sum(axis=1);points=[]
        for j in range(len(v)):
            keep=(nbits[:,j]==0)&(rem>=0)&(rem<=2*v[j]);q=z[keep].copy();q[:,j]+=rem[keep];points.append(q)
        y=np.unique(np.vstack(points),axis=0);assert np.all(y.sum(axis=1)==S[i]) and np.all((y>=0)&(y<=2*v))
        return y
    choices=[]
    for i in sharp:
        y=endpoints(i);c=25*((y@A)*y).sum(axis=1);assert np.min(c)==4*S[i]**2
        choices.append(y[c==4*S[i]**2])
    d=len(sharp);conn={}
    for a in range(d):
      for b in range(d):
        if a==b:continue
        cost=25*(choices[a]@A)@choices[b].T;target=4*S[sharp[a]]*S[sharp[b]];assert cost.min()<=target
        ok=cost<=target if cost.min()==target else np.ones_like(cost,dtype=bool)
        conn[a,b]=[sum(1<<int(i)for i in np.flatnonzero(v))for v in ok]
    def visit(dom,chosen):
        if not dom:yield [chosen[a]for a in range(d)];return
        l=min(dom,key=lambda x:(dom[x].bit_count(),x));mask=dom.pop(l)
        while mask:
            b=mask&-mask;x=b.bit_length()-1;mask^=b;sub={j:c&conn[l,j][x]for j,c in dom.items()}
            if all(sub.values()):yield from visit(sub,{**chosen,l:x})
    patterns=list(visit({i:(1<<len(v))-1 for i,v in enumerate(choices)},{}))
    extras=packet['extra'];assert len(extras)==2 and len(set(sharp+extras))==d+2
    u,v=extras;L=lcm(*map(int,S[sharp+extras]));den=4*L*L
    U=endpoints(u)*(L//int(S[u]));Z=endpoints(v)*(L//int(S[v]))
    Y=np.array([[choices[j][h]*(L//int(S[sharp[j]]))for j,h in enumerate(q)] for q in patterns])
    K=len(patterns);ls=packet['terms'];W=sum(w for i,j,w in ls)
    assert 0<W and W*25*L*L<2**63
    assert all(type(i)is type(j)is type(w)is int and 0<=i<=j<d+2 and w>0 for i,j,w in ls)
    ded=25*(U@A)@Z.T;ds=25*(Y@A)
    linearu=np.zeros((K,len(U)),np.int64);linearv=np.zeros((K,len(Z)),np.int64)
    const=np.zeros(K,np.int64);crossw=0
    for i,j,w in ls:
        if j<d:const+=w*(ds[:,i]*Y[:,j]).sum(axis=1)
        elif i<d:
            if j==d:linearu+=w*(ds[:,i]@U.T)
            else:linearv+=w*(ds[:,i]@Z.T)
        elif i==d==j:linearu+=25*w*((U@A)*U).sum(axis=1)
        elif i==j:linearv+=25*w*((Z@A)*Z).sum(axis=1)
        else:crossw+=w
    core=crossw*ded;vals=[]
    for k in range(K):
        result=core+linearu[k,:,None]+linearv[k,None,:];vals.append(F(int(const[k])+int(result.min()),W*den))
    assert min(vals)>1
    return {'source_sha256':PINS[flag],'sharp':sharp,'extra':extras,'necessary_sharp_patterns':K,'new_endpoint_counts':[len(U),len(Z)],
            'all_compatible_assignments_scanned':K*len(U)*len(Z),'positive_dual_terms':len(ls),
            'strict_lower_ratio':str(min(vals)),'per_pattern_minimum':[str(t)for t in vals]}
if __name__=='__main__':print(json.dumps(audit(),indent=2))
