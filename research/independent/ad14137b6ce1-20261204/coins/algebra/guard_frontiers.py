"""Exact finite safety proof using downward-closed spare-capacity profiles."""
from functools import cache
from itertools import product
import argparse


def cap(d,guards):
    return max([min(2,d),(d-1)//3]+[h for h,t in enumerate(guards,3) if d>=t])


@cache
def unit(c,x,y,k,b,inc):
    ret=0
    for ci in (0,1):
        z=b+ci-2*c
        if abs(z)>1:continue
        xx=min(k,x+inc-(z==1));yy=min(k,y+inc-(z==-1))
        if xx<0 or yy<0:continue
        for u in range(xx+1):
            ret |= ((1<<(yy+1))-1) << ((ci*(k+1)+u)*(k+1))
    return ret


@cache
def advance(mask,k,b,inc):
    ret=0;n=k+1
    while mask:
        low=mask&-mask;v=low.bit_length()-1;mask-=low
        t,y=divmod(v,n);c,x=divmod(t,n)
        ret |= unit(c,x,y,k,b,inc)
    return ret


def pareto(S):
    result=[]
    for x in sorted(set(S),key=int.bit_count):
        if all(y&x!=y for y in result):result.append(x)
    return frozenset(result)


def evaluate(guards,k=4,maxdepth=140,first_failure=True):
    n=k+1
    first=((1<<(min(k,1)+1))-1)
    states=frozenset({ first|(first<<(n*n)) })
    seen={};first_bad=0;maxstates=0
    for d in range(2,maxdepth+1):
        key=(d%3,states)
        if d>max(23,max(guards)):
            if key in seen:return ('pass',seen[key],d,first_bad,maxstates)
            seen[key]=d
        inc=cap(d,guards)-cap(d-1,guards)
        c0mask=(1<<(n*n))-1
        if any(not(advance(st,k,1,inc)&c0mask) for st in states):
            if not first_bad:first_bad=d
            if first_failure:return ('bad',d)
        states=pareto(advance(st,k,b,inc) for st,b in product(states,(0,1)))
        maxstates=max(maxstates,len(states))
        if not min(states):return ('dead',d,first_bad)
    return ('incomplete',maxdepth,first_bad,maxstates)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--guards',required=True)
    p.add_argument('--clip',type=int,default=4)
    p.add_argument('--ignore-short',action='store_true')
    a=p.parse_args()
    print(evaluate(tuple(map(int,a.guards.split(','))),k=a.clip,first_failure=not a.ignore_short))
