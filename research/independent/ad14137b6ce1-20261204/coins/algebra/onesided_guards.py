"""Conservative determinization allowing only the longer signed side to be protected."""
from functools import cache
from itertools import product
from guard_frontiers import cap,pareto


@cache
def atom(cx,sign,ci,credit,gain,k,g,bit,inc):
    out=0
    n=g*2+1
    for co in (0,1):
        z=bit+co-2*ci
        if abs(z)>1:continue
        q=sign*z
        c=min(k,credit+inc-(q==1))
        delta=min(g,gain+q)
        if c<0 or delta< -g:continue
        off=((cx*2+co)*(k+1))*n
        # Smaller credit, lower gain always give harder future completions.
        mask=(1<<(delta+g+1))-1
        for j in range(c+1):out |= mask << (off+j*n)
    return out


@cache
def nextmask(st,bit,inc,k,g):
    out=0
    n=g*2+1
    while st:
        low=st&-st;st-=low
        i,dd=divmod(low.bit_length()-1,n)
        t,cc=divmod(i,k+1)
        cx,ci=divmod(t,2)
        out |= atom(cx,1 if cx==0 else -1,ci,cc,dd-g,k,g,bit,inc)
    return out


def startmask(present,k,g):
    # Top bit one: either +half with carry=0, or top carry with no
    # half bit, incoming carry=1. Both orientation conventions exclude
    # a negative half bit by the unconditional normalization.
    out=0;n=2*g+1
    for ci,positive in ((0,1),(1,0 if present else 1)):
        for o in (0,1):
            credit=1-(positive if o==0 else 0)
            delta=positive if o==0 else -positive
            off=((o*2+ci)*(k+1))*n
            for j in range(min(k,credit)+1):
                out |= ((1<<(min(g,delta)+g+1))-1)<<(off+j*n)
    return out


def acceptmask(k,g):
    n=2*g+1
    return sum(1<<(((o*2)*(k+1)+j)*n+v+g) for o in (0,1) for j in range(k+1) for v in range(g+1))


def test(guards,k,g,present,maxd=80):
    states=frozenset({startmask(present,k,g)});acc=acceptmask(k,g);seen={};peak=1
    for d in range(2,maxd+1):
        key=(d%3,states)
        if d>max(22,max(guards)):
            if key in seen:return ('pass',seen[key],d,peak)
            seen[key]=d
        inc=cap(d,guards)-cap(d-1,guards)
        if any(not(nextmask(st,1,inc,k,g)&acc) for st in states):
            return ('bad',d,len(states))
        states=pareto(nextmask(st,b,inc,k,g) for st,b in product(states,(0,1)))
        peak=max(peak,len(states))
    return ('incomplete',maxd,peak)


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--guards',default='7,8,15,19');p.add_argument('--k',type=int,default=3);p.add_argument('--g',type=int,default=5);p.add_argument('--limit',type=int,default=80)
    args=p.parse_args();gs=tuple(map(int,args.guards.split(',')))
    for present in (False,True):print(gs,args.k,args.g,present,test(gs,args.k,args.g,present,args.limit),flush=True)
