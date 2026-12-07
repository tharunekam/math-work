"""Realize a long regular collar with literal marked integral projective matrices."""
from collections import deque
import json


def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return proj((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))


def proj(x):
    return min(x,tuple(-i for i in x))


def inv(x):
    a,b,c,d=x
    return proj((d,-b,-c,a))


I=proj((1,0,0,1));S=proj((0,-1,1,0)); T={e:proj((1,e,0,1)) for e in (1,-1)}
W={e:proj((2,e,e,1)) for e in (1,-1)}; E={e:proj((3,-e,e,0)) for e in (1,-1)}


def run(e):
    lo=-40;hi=40
    sign=lambda i:e*(-1 if i%2 else 1)
    high={0:I}
    for i in range(hi):
        high[i+1]=mul(mul(high[i],T[sign(i)]),S)
    for i in range(-1,lo-1,-1):
        high[i]=mul(mul(high[i+1],S),T[-sign(i)])
    level={}
    def add(x,d):
        assert x not in level or level[x]==d
        level[x]=d
    for i,x in high.items():
        add(x,2);add(mul(x,S),1)
    for i in range(lo,hi):
        mid=mul(high[i+1],T[sign(i)])
        add(mid,1);add(mul(mid,S),0);add(mul(mid,T[sign(i)]),0)
    checks=0
    for i in range(-20,21):
        x=high[i];a=sign(i)
        for y,expected in [(mul(x,S),W[a]),(mul(x,T[-a]),E[a])]:
            B={y};front={y}
            for _ in range(10):
                nxt={mul(z,j) for z in front for j in (S,T[1],T[-1])}
                front=(nxt & level.keys())-B
                B.update(front)
            matches=[A for A in [*W.values(),*E.values()] if mul(mul(y,A),A) in B]
            assert matches==[expected]
            checks+=1
    return dict(start_phase=e,faces=hi-lo,actual_projective_vertices=len(level),
                literal_ten_step_middle_tests=checks)


print(json.dumps([run(1),run(-1)],separators=(',',':')))
