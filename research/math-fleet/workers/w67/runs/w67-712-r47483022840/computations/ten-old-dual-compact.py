"""Produce small exact dual certificates for ten-defect residual old rows.
The LP solver only proposes weights. Verification uses Python integers.
"""
import base64, json, sys
import numpy as np
from scipy.optimize import linprog

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3

def geometry():
    pts=[(a,b,c) for a in range(3) for b in range(3) for c in range(3) if (a or b or c)==1]
    pg,ex=[],[]
    for m in range(8192):
        if m.bit_count()==3:
            (ex if det(*[pts[i] for i in range(13) if m>>i&1]) else pg).append(m)
    fs=[m for m in range(8192) if m.bit_count()==5]
    fm=[sum(1<<i for i,t in enumerate(pg) if f&t==t) for f in fs]
    assert (len(pg),len(ex),len(fs))==(52,234,1287) and all(fm)
    return ex,fs,fm

def verify(rows,ex,w,bound):
    return len(w)==len(rows) and all(x>=0 for x in w) and all(sum(x for f,x in zip(rows,w) if e&f==e)<=bound for e in ex) and sum(w)>15*bound

def screen(path):
    ex,fs,fm=geometry(); cert=0; unresolved=0; exlabels=0; ulabels=0; max_width=0; max_bound=0
    for line in open(path):
        if not line.startswith('seed='): continue
        v=dict(p.split('=') for p in line.split()); d=int(v['seed']); orb=int(v['orbit'])
        if int(v['status'])==0: continue
        rows=[f for f,m in zip(fs,fm) if m&~d==0]
        assert len(rows)==int(v['rows'])
        A=np.array([[int(e&f==e) for f in rows] for e in ex],dtype=np.int64)
        sol=linprog(-np.ones(len(rows)),A_ub=A,b_ub=np.ones(len(ex)),bounds=(0,None),method='highs')
        found=False
        if sol.success and -sol.fun>15:
            for scale in list(range(1,256))+[512,1024,4096,1000000]:
                for rounding in [np.rint,np.floor]:
                    w=list(map(int,rounding(np.maximum(sol.x,0)*scale)))
                    b=max(map(int,A@np.array(w,dtype=np.int64)))
                    if sum(w)<=15*b: continue
                    assert verify(rows,ex,w,b)
                    width=max(1,(max(w).bit_length()+7)//8)
                    enc=base64.b64encode(b''.join(x.to_bytes(width,'little') for x in w)).decode()
                    raw=base64.b64decode(enc); decoded=[int.from_bytes(raw[i:i+width],'little') for i in range(0,len(raw),width)]
                    assert decoded==w and verify(rows,ex,decoded,b)
                    print(json.dumps({'seed':d,'orbit':orb,'status':'excluded','bound':b,'sum':sum(w),'width':width,'weights':enc},separators=(',',':')),flush=True)
                    cert+=1; exlabels+=orb; max_width=max(max_width,width); max_bound=max(max_bound,b); found=True; break
                if found: break
        if not found:
            unresolved+=1; ulabels+=orb
            print(json.dumps({'seed':d,'orbit':orb,'status':'unknown','lp':float(-sol.fun) if sol.success else None},separators=(',',':')),flush=True)
    assert cert+unresolved==153 and exlabels+ulabels==594672
    print(json.dumps({'certificates':cert,'excluded_labelled':exlabels,'unresolved':unresolved,'unresolved_labelled':ulabels,'max_width':max_width,'max_bound':max_bound},separators=(',',':')))

if __name__=='__main__': screen(sys.argv[1])
