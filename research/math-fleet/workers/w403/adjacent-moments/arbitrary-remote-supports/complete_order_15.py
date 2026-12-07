"""Arbitrary-precision continuation of the complete fifteen-mark residual list."""
from math import factorial
import json

ROWS=[[691517,47,144684460222480772],[691517,47,1297605964829327748],[691517,47,721145212525904260],[1849813,47,585784611067429048],[2333155,47,432667038782193728],[5409151,47,477668550486704128],[6005753,47,369453499152700704],[6581849,47,72620647695253636],[6706045,47,77969985888137236],[8459317,47,10274250174931238],[9175947,47,101930777457197060]]
BITS=280
F=180
N=15
P=N+2
DEG=21
Q=1<<BITS
MOD=(1<<(F+1))-1


def ceildiv(a,b):return (a+b-1)//b


def move(state,e,bit,m):
    t,s,tm,sm,mask,count=state
    odd=((tm[1]-sm[1])>>e)&1
    t=t[:];s=s[:];tm=tm[:];sm=sm[:]
    if bit:
        mask|=1<<e;count+=1
        for j in range(P,0,-1):t[j]+=t[j-1]>>e
        for d in range(1,DEG):tm[d]=(tm[d]+(d+2)*(tm[d+1]<<e))&MOD
    if bit!=odd:
        for j in range(DEG-1):s[j]+=s[j+1]>>e
        for d in range(1,DEG):sm[d]=(sm[d]+d*(sm[d+1]<<e))&MOD
    return t,s,tm,sm,mask,count


def verify():
    lower=upper=Q
    grouped={}
    for m,k,mask in ROWS:grouped.setdefault(m,[]).append((k,mask))
    output=[]
    for m in range(2,max(grouped)+1):
        a,b=lower*m,upper*m
        shift=a.bit_length()-1-BITS
        lower=a>>shift;upper=ceildiv(b,1<<shift)
        if m not in grouped:continue
        for k,mask in grouped[m]:
            c=(Q>>(k+1))*factorial(P)
            # Any feasible factorial mantissa lies strictly between one and two.
            assert c*(m-1)>Q*m and c*P<2*Q*(P-1)
            t=[(Q>>(k+1))*factorial(j) for j in range(P+1)]
            s=[lower]
            for j in range(1,DEG):s.append(s[-1]//(m-j+1))
            state=(t,s,[1]*(DEG+1),[1]*(DEG+1),0,0)
            for e in range(1,61):state=move(state,e,(mask>>e)&1,m)
            assert state[4]==mask
            us=ceildiv(8*Q,m);ut=ceildiv(4*c,P)
            assert (m-2)*(m-1)//2 > N*(F+BITS+4)+128
            count=0;depth=60;live=[]
            todo=[(state,61)]
            while todo:
                v,e=todo.pop();count+=1;depth=max(depth,e-1)
                t,s,tm,sm,bits,used=v
                if used>=N:continue
                full=ceildiv(ut,1<<(e-1))
                far=full-(full>>(N-used-1))+1
                if s[0]>t[P]+far+4*F or t[P]>s[0]+ceildiv(us,1<<(e-1))+2*(upper-lower)+4*F:continue
                if e>F:live.append(bits);continue
                todo.append((move(v,e,0,m),e+1))
                todo.append((move(v,e,1,m),e+1))
            assert not live, (m,live)
            output.append(dict(ordinary=m,phase=k,start_mask=mask,nodes=count,last_depth=depth,remaining=[]))
    return dict(precision=BITS,cap=F,initial_depth=60,initial_count=len(ROWS),rows=output)


if __name__=='__main__':print(json.dumps(verify(),sort_keys=True,indent=2))
