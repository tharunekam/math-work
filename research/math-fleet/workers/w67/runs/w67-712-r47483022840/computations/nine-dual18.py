"""Nine-defect old-row dual screen at extra budget 18.
LP proposes weights; exact Python integer inequalities certify every exclusion.
Non-excluded cases, including all solver failures, remain eligible.
"""
import base64,json,sys,multiprocessing as mp
import numpy as np
from scipy.optimize import linprog

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3
pts=[(a,b,c) for a in range(3) for b in range(3) for c in range(3) if (a or b or c)==1]
pg,ex=[],[]
for m in range(8192):
    if m.bit_count()==3:
        (ex if det(*[pts[i] for i in range(13) if m>>i&1]) else pg).append(m)
fs=[m for m in range(8192) if m.bit_count()==5]
fm=[sum(1<<i for i,t in enumerate(pg) if f&t==t) for f in fs]
assert (len(pg),len(ex),len(fs))==(52,234,1287) and all(fm)
Fm=np.array(fm,dtype=np.int64)
Aall=np.array([[int(e&f==e) for f in fs] for e in ex],dtype=np.int64)

def solve(v):
    d=v['seed'];orb=v['orbit'];indices=np.flatnonzero((Fm&~d)==0)
    rows=[fs[i] for i in indices];assert len(rows)==v['rows']
    A=Aall[:,indices]
    sol=linprog(-np.ones(len(rows)),A_ub=A,b_ub=np.ones(len(ex)),bounds=(0,None),method='highs',options={'threads':1})
    if sol.success and -sol.fun>18:
        for scale in list(range(1,256))+[512,1024,4096,1000000]:
            for rounding in (np.rint,np.floor):
                w=list(map(int,rounding(np.maximum(sol.x,0)*scale)))
                b=max(map(int,A@np.array(w,dtype=np.int64)))
                if sum(w)<=18*b:continue
                # Independent unbounded integer check directly on point masks.
                assert all(x>=0 for x in w) and all(sum(x for f,x in zip(rows,w) if e&f==e)<=b for e in ex) and sum(w)>18*b
                width=max(1,(max(w).bit_length()+7)//8)
                enc=base64.b64encode(b''.join(x.to_bytes(width,'little') for x in w)).decode()
                raw=base64.b64decode(enc);decoded=[int.from_bytes(raw[i:i+width],'little') for i in range(0,len(raw),width)]
                assert decoded==w
                return dict(seed=d,orbit=orb,status='excluded',rows=len(rows),bound=b,weight_sum=sum(w),width=width,weights=enc)
    return dict(seed=d,orbit=orb,status='unknown',lp=float(-sol.fun) if sol.success else None)

def main(path,certfile,lo,hi):
    vs=[];seen=set()
    for line in open(path):
        if line.startswith('seed='):
            v=dict((k,int(t)) for k,t in (p.split('=') for p in line.split()));assert v['status'] in (-1,1) and v['seed'].bit_count()==9 and v['seed'] not in seen
            seen.add(v['seed']);vs.append(v)
    assert len(vs)==447865 and sum(v['orbit'] for v in vs)==2475639712
    vs.sort(key=lambda v:(-v['rows'],v['seed']))
    vs=vs[lo:hi]
    labelled=sum(v['orbit'] for v in vs)
    n=0;excluded=0;exlabels=0;solver_failures=0
    with mp.Pool(4) as pool,open(certfile,'w') as out:
        for result in pool.imap(solve,vs,chunksize=16):
            n+=1
            if result['status']=='excluded':
                excluded+=1;exlabels+=result['orbit'];out.write(json.dumps(result,separators=(',',':'))+'\n')
            elif result['lp'] is None:solver_failures+=1
        out.flush()
    assert n==len(vs)
    print(json.dumps(dict(lo=lo,hi=hi,tested=n,excluded=excluded,excluded_labelled=exlabels,remaining=n-excluded,remaining_labelled=labelled-exlabels,solver_failures=solver_failures),separators=(',',':')))
if __name__=='__main__':main(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
