"""Independent exact completion with eleven ordinary marks and unbounded exponents."""
from math import factorial
import json

ROWS=[[1428691,24,550844498570,62],[2670209,24,54997064647248,62],[9637635,24,329853639401736,62],[9917385,24,738897591010560,62]]
BITS=280
F=180
N=11
P=N
DEG=31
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
        for d in range(1,DEG):tm[d]=(tm[d]+d*(tm[d+1]<<e))&MOD
    if bit!=odd:
        for j in range(DEG-1):s[j]+=s[j+1]>>e
        for d in range(1,DEG):sm[d]=(sm[d]+(d+2)*(sm[d+1]<<e))&MOD
    return t,s,tm,sm,mask,count


def verify():
    lower=upper=Q
    grouped={}
    for m,k,mask,depth in ROWS:grouped.setdefault(m,[]).append((k,mask,depth))
    output=[]
    for m in range(2,max(grouped)+1):
        a,b=lower*m,upper*m
        shift=a.bit_length()-1-BITS
        lower=a>>shift;upper=ceildiv(b,1<<shift)
        if m not in grouped:continue
        for k,mask,cut in grouped[m]:
            c=(Q>>(k+1))*factorial(P)
            # Any feasible factorial mantissa lies strictly between one and two.
            assert c*(m-1)>Q*m and c*P<2*Q*(P-1)
            t=[(Q>>(k+1))*factorial(j) for j in range(P+1)]
            s=[lower]
            for j in range(1,DEG):s.append(s[-1]//(m-j+1))
            state=(t,s,[1]*(DEG+1),[1]*(DEG+1),0,0)
            for e in range(1,cut+1):state=move(state,e,(mask>>e)&1,m)
            assert state[4]==mask
            us=ceildiv(8*Q,m);ut=ceildiv(4*c,P)
            assert (m-2)*(m-1)//2 > N*(F+BITS+4)+128
            count=0;depth=cut;live=[]
            todo=[(state,cut+1)]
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
            output.append(dict(exceptional_terminal=m,phase=k,start_mask=mask,nodes=count,last_depth=depth,remaining=[]))
    return dict(precision=BITS,cap=F,initial_depths=[62],initial_count=len(ROWS),nodes=sum(r["nodes"] for r in output),last_depth=max(r["last_depth"] for r in output),remaining=[],cases=[[r["exceptional_terminal"],r["start_mask"],r["nodes"],r["last_depth"]] for r in output])


if __name__=='__main__':print(json.dumps(verify(),sort_keys=True,indent=2))
