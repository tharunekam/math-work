"""All two-variable periodic endpoint families for the two remaining countable slopes."""
from fractions import Fraction as F
from math import lcm
from loop_sieve import eventual_value, primes_upto, simple_cycles, square, sieve_moving
from ratio_graph import periodic_ratio
from endpoint_graph import live_graph


def parameters(r):
    starts,edges=live_graph(r)
    cycles=simple_cycles(edges)
    def walk(s,word,pieces):
        if s not in cycles:
            for t in edges[s]:
                yield from walk(t,word+str(t[0]),pieces)
            return
        states=[s]; t=cycles[s]
        while t!=s:
            states.append(t);t=cycles[t]
        v=''.join(str(x[0]) for x in states[1:]+[s])
        yield pieces,word,v
        for i,s0 in enumerate(states):
            for t in edges[s0]:
                if t!=cycles[s0]:
                    post=''.join(str(x[0]) for x in states[1:i+1])+str(t[0])
                    yield from walk(t,post,pieces+[(word,v)])
    for s in starts:
        if s not in edges: continue
        for pieces,post,end in walk(s,str(s[0]),[]):
            tail=eventual_value(post,end)
            if not pieces:
                yield (tail,),()
                continue
            tail/=10**len(post)
            # Starting from the right, insert each fixed word and optional full block:
            # value=(int(word)+rep)/10^len(word)+(tail-rep)/10^len(word)*10^(-width*k).
            coeffs=[tail]
            for j in reversed(range(len(pieces))):
                word,v=pieces[j];rep=F(int(v),10**len(v)-1)
                w=1 if j==0 else 10**len(word)
                coeffs=[(int(word)+rep)/w,(coeffs[0]-rep)/w,*[z/w for z in coeffs[1:]]]
            widths=tuple(len(v) for _,v in pieces)
            # Compare the free variables against direct evaluation of complete
            # ultimately periodic words at several independent choices.
            for choice in ((0,)*len(pieces),(1,)*len(pieces),tuple(range(2,2+len(pieces)))):
                full=''.join(word+v*k for (word,v),k in zip(pieces,choice))+post
                assert periodic_ratio(full,end)==r
                exact=eventual_value(full,end)/10**(len(full)-len(pieces[0][0]))
                approx=coeffs[0]; divisor=1
                for coef,width,k in zip(coeffs[1:],widths,choice):
                    divisor*=10**(k*width);approx+=coef/divisor
                assert exact==approx
            yield tuple(coeffs), widths


def sieve_two(coeffs,widths,scale,period,prime_bound):
    import numpy as np
    den=lcm(*(x.denominator for x in coeffs))
    raw=[int(scale*x*den**2) for x in coeffs]
    alive=np.ones((period,period),dtype=bool)
    terms=np.arange(period)
    used=[]
    for p in primes_upto(prime_bound):
        qs=[pow(10,-w,p) for w in widths]
        if any(pow(q,period,p)!=1 for q in qs):
            continue
        a,b,c=raw;odd=False
        while a%p==b%p==c%p==0:
            a//=p;b//=p;c//=p;odd=not odd
        powers=[]
        for q in qs:
            f=1;t=[]
            while True:
                t.append(f);f=f*q%p
                if f==1:break
            powers.append(np.array(t,dtype=np.int64))
        x,y=powers
        values=(a%p+(b%p)*x[:,None]+(c%p)*(x[:,None]*y[None,:]%p))%p
        if odd:
            good=values==0
        else:
            qr=np.zeros(p,dtype=bool)
            qr[(np.arange(p,dtype=np.int64)**2)%p]=True
            good=qr[values]
        if good.all(): continue
        alive &= good[np.ix_(terms%len(x),terms%len(y))]
        used.append(p)
        if not alive.any():
            return True,p
    return False,len(used)


if __name__=='__main__':
    from collections import Counter
    for r in [F(11,58),F(50,99)]:
        counts=Counter()
        examples=[]
        for c,w in sorted(set(parameters(r*r)),key=str):
            counts['templates_'+str(len(w))]+=1
            for s in (2,20):
                if not w: passed=square(s*c[0])
                elif len(w)==1: passed=not sieve_moving(c[0],c[1],w[0],s)
                else:
                    assert len(w)==2
                    passed=True
                    for period in [60,420,2520]:
                        rejected,prime=sieve_two(c,w,s,period,1000)
                        if rejected:
                            counts['resolved_by_period_'+str(period)]+=1
                            passed=False
                            break
                if passed: examples.append((c,w,s))
        print(r,dict(sorted(counts.items())),'unresolved',len(examples),flush=True)
        if examples: print('still open:',examples,flush=True)
