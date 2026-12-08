from replay import *
cases=[([[5,13,17],[101,109,113]],t) for t in (12,28,64)]+[([[5,13,17],[101,109,113],[1009,1013,1021]],t) for t in (8,16)]
out=[]
for blocks,T in cases:
    q,ps,(A,B)=masks(blocks,T); count=far=0; minfactor=None; maxrat=(0,1)
    for X,Y in [(A,B),(B,A)]:
        for a in X:
            U=norm(a)//q; rows=defaultdict(list)
            for b in Y:rows[norm(sub(a,b))].append(b)
            for bs in rows.values():
                for b in bs:
                    C=prod(p for p in ps if (a[0]*b[1]-a[1]*b[0])%p)
                    if C>2*T*U*U:far+=1;assert len(bs)==1
                for b,c in combinations(bs,2):
                    dx,dy=sub(b,c);g=gcd(abs(dx),abs(dy));d=(dx//g,dy//g);M=norm(d)
                    h=a[0]*d[0]+a[1]*d[1]
                    E=prod(p for p in ps if M%p==0 and h%p==0)
                    F=prod(p for p in ps if M%p and h%p==0);G=q//(E*F);Q=q//E;J=(g//G)**2*(M//E)
                    assert g%G==M%E==0 and J%2==0 and J>=2 and Q*J<=4*T*F*F and Q<=2*T*U*U
                    count+=1;minfactor=J if minfactor is None else min(minfactor,J)
                    den=2*T*U*U
                    if Q*maxrat[1]>maxrat[0]*den:maxrat=(Q,den)
    result=dict(n=len(A),T=T,collisions=count,far_edges=far,min_J=minfactor,max_Q_over_2TU2=maxrat)
    out.append(result);print(json.dumps(result),flush=True)
with open('parity-receipt.json','w') as f:json.dump(out,f,indent=2)
