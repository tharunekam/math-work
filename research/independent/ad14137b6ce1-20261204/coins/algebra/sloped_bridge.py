"""Optional weaker conditional corridor goals using the same signed automaton."""
from itertools import product
from math import gcd
from onesided_guards import acceptmask, nextmask, pareto, startmask


def check(num,den,offset,guards,k,g,present,limit=320,allwidths=True):
    def cap(d):
        allowance=(den*(d-offset))//num
        return max([min(2,d),allowance if allowance>=len(guards)+3 else 0]+[h for h,t in enumerate(guards,3) if d>=t])
    period=num//gcd(num,den)
    periodic_from=max(max(guards)+1,(num*max(6,len(guards)+2)+den-1)//den+offset+1)
    states=frozenset({startmask(present,k,g)});acc=acceptmask(k,g);seen={};peak=1;bad=[]
    for d in range(2,limit+1):
        key=(d%period,states)
        if d>=periodic_from:
            if key in seen:return ('pass',seen[key],d,peak,bad)
            seen[key]=d
        inc=cap(d)-cap(d-1)
        if any(not(nextmask(st,1,inc,k,g)&acc) for st in states):
            bad.append(d)
            if allwidths:return ('bad',d,len(states))
        states=pareto(nextmask(st,b,inc,k,g) for st,b in product(states,(0,1)))
        if 0 in states:return ('dead',d,bad)
        peak=max(peak,len(states))
    return ('incomplete',peak,bad)


if __name__=='__main__':
    for num,den in [(13,4),(10,3),(7,2),(18,5),(11,3),(15,4),(19,5),(23,6),(4,1)]:
        for k,g in [(4,7),(5,9),(3,5)]:
            res=check(num,den,1,(7,8,14,17),k,g,False,180)
            print(num,den,k,g,res,flush=True)
            if res[0]=='pass':break
