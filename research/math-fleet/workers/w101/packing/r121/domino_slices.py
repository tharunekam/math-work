"""Generate primitive slicing dissections into distinct geometrically similar dominoes."""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import gcd
import json
import sys

def scaled(mask,z):
    if z==1:return mask
    ans=0
    while mask:
        bit=mask&-mask;k=bit.bit_length();ans |= 1<<(z*k-1);mask ^= bit
    return ans

def generate(cap,order,max_states):
    leaf=(2,1,1)
    levels={1:[leaf]};parent={leaf:None};squares={}
    for n in range(2,order+1):
        new=set()
        for i in range(1,n//2+1):
            j=n-i
            for ia,A in enumerate(levels.get(i,[])):
                for ib,B in enumerate(levels.get(j,[])):
                    if i==j and ib<ia:continue
                    for at in (False,True):
                        for bt in (False,True):
                            w,h=(A[1],A[0]) if at else A[:2]
                            x,y=(B[1],B[0]) if bt else B[:2]
                            d=gcd(h,y);u,v=y//d,h//d
                            if u*A[2].bit_length()>cap or v*B[2].bit_length()>cap:continue
                            ma=scaled(A[2],u);mb=scaled(B[2],v)
                            if ma&mb:continue
                            W,H=u*w+v*x,u*h;transpose=W<H
                            out=(max(W,H),min(W,H),ma|mb)
                            if out in new:continue
                            new.add(out);parent[out]=(A,at,u,B,bt,v,transpose)
                            if W==H:squares[out[2]]=out
                            if len(new)>=max_states:break
                        if len(new)>=max_states:break
                    if len(new)>=max_states:break
                if len(new)>=max_states:break
            if len(new)>=max_states:break
        levels[n]=sorted(new,key=lambda r:(r[2].bit_length(),max(r[0],r[1]),r[2]))
        print('level',n,'shapes',len(new),'square inventories',len(squares),'truncated',len(new)>=max_states,flush=True)
        if not new:break
    def coordinates(v):
        if parent[v] is None:return [(1,0,0,2,1)]
        A,at,u,B,bt,z,trans=parent[v]
        L=coordinates(A);R=coordinates(B);ww=A[1] if at else A[0]
        box=[]
        for src,rot,a,dx in [(L,at,u,0),(R,bt,z,u*ww)]:
            for k,x,y,w,h in src:
                if rot:x,y,w,h=y,x,h,w
                x=a*x+dx;y=a*y;w=a*w;h=a*h
                if trans:x,y,w,h=y,x,h,w
                box.append((a*k,x,y,w,h))
        return box
    return {m:(node[0],coordinates(node)) for m,node in squares.items()}

if __name__=='__main__':
 r=generate(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
 print('squares',len(r),sorted((m.bit_length(),s,str(m)) for m,(s,_) in r.items())[:12],flush=True)
