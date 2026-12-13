from search import *

def grouped(shifts):
    b=2*len(shifts);gs=[(x+j,1) for x in shifts for j in (0,2)];ns=list(map(norm,gs))
    if min(ns)<=1 or any(n%2==0 for n in ns) or any(gcd(a,c)>1 for a,c in combinations(ns,2)):return None
    P=prod(ns);ws=[gp(gs[:j]+gs[j+1:]) for j in range(b)]
    A=[];B=[]
    for w in product(range(3),repeat=b):
        if w==(1,)*b:continue
        x=y=0
        for k,(u,v) in zip(w,ws):
            if k==1:x+=u;y+=v
            elif k==2:x-=v;y+=u
        (B if sum(k!=0 for k in w)%2 else A).append((x,y))
    assert len(A)==len(B) and len(set(A+B))==len(A)+len(B)
    if max(map(norm,A+B))>=P:return None
    return A,B,P,ns

def extend(shifts,start):
    start+=start%2
    used=prod(x*x+1 for t in shifts for x in (t,t+2))
    while gcd(used,(start*start+1)*((start+2)**2+1))!=1:start+=2
    return shifts+[start]

def run():
    rows=[]
    for r in (2,3):
        b=2*r;expected=(2*7**b-2*(-1)**b-5**b+(-3)**b)//8-2**(b-1)+(b%2)-2*r
        for mode in ('compact','separated'):
            for seed in (2,8,20,100):
                ts=[seed]
                while len(ts)<r:ts=extend(ts,ts[-1]+4 if mode=='compact' else ts[-1]**4+100)
                m=grouped(ts)
                if m is None:continue
                A,B,P,ns=m;K,h,pa,pb=counts(A,B)
                assert K<=expected
                rows.append(dict(r=r,mode=mode,shifts=list(map(str,ts)),n=len(A),expected=expected,K=K,P=str(P),norms=list(map(str,ns)),hash=h,pinsA=pa,pinsB=pb))
    return rows
if __name__=='__main__':print(json.dumps(run(),separators=(',',':')))
