"""Experimental exact simultaneous-terminal window expansion for force383.

After locating a lower bound m for the actual minimum support prime, every
support element below 2*m-1 is terminal. The optional wider limit also checks
all possible smaller donors against a fixed cap before declaring an interval
terminal. A subset's odd costs are paid jointly before any selected value is
added as a token. Checked arithmetic retains or rejects all possible subsets.
"""
import argparse
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from audit_linear_caps import S,price,prime_floor,pure,cd
import json
from math import prod
from pathlib import Path
import time
import singleton_half_search as sh


def solve(label,width,limit,seconds,exchange=False):
    begin=time.monotonic()
    counts=Counter(); stats=sh.Stats();maxima=Counter();intervals=Counter();frontier=[]
    stack=[(sh.ROOTS[label][1],0)]
    def rest_of(d,ps):
        out=[]
        for q in ps:
            if d%q==0:d//=q
            else:out.append(q)
        assert d==1
        return tuple(out)
    while stack:
        if counts['visited']>=limit or time.monotonic()-begin>seconds:
            frontier+=['resource_limit']*len(stack);break
        (ps,v,N),dep=stack.pop()
        s=ps,v,N;num,den=sh.ratio(s)
        counts['visited']+=1;maxima['depth']=max(maxima['depth'],dep)
        if sh.singleton_half(s,num,den):
            counts['leaves']+=1;continue
        kids,why=sh.children(s,num,den,stats)
        if why:
            frontier.append(why);continue
        counts['branches']+=1
        if not kids:counts['empty_ordinary']+=1;continue
        c=2*len(ps)+4;U=c*den//(num-den)+c
        m=min(r for r,_ in kids)
        D=prod(ps)
        # If r divides i+1 for two support primes then i >= 2*r-1.
        # The first nonterminal within an expanded interval has a terminal
        # donor among ordinary candidates. Only inspect potential parent
        # values below the proposed boundary; all exclusions are one-sided.
        T=min(U+1, max(2*m-1,width*m))
        if width<=2:T=min(U+1,2*m-1)
        else:
            for r,child in kids:
                if 2*r-1>=T:continue
                d=(r+1)>>(child[1]-v)
                for k in range(1,1+(T//(2*r))):
                    i=2*k*r-1
                    if i>=T:break
                    odd=k//(k&-k)
                    # k < m so its odd factors must be bought from the
                    # original budget after already paying d. Skip the
                    # optional improvement if this size precondition fails.
                    if k<m and (D//d)%odd:continue
                    if sh.g.composite(i):continue
                    T=i
                    break
        win=sorted((r,child[1]-v,(r+1)>>(child[1]-v)) for r,child in kids if r<T)
        assert win and m<N+T
        counts['window_candidates']+=len(win)
        maxima['window_candidates']=max(maxima['window_candidates'],len(win))
        intervals[len(win)]+=1
        outs=[]
        if exchange:
            m0=min(ps,default=1)
            def weight(q):
                return Fraction(max(price(prime_floor(q,T)),S+cd(S,max(T,2*q*m0-1)-1)),S)
            price_rows={q:weight(q) for q in set(ps)|{r for r,_,_ in win}}
            budget_w=prod(price_rows[q] for q in ps)
            cap0=budget_w*Fraction(pure(T),S)
            need=Fraction(num,den)
            gain={}
            for r,a,d in win:
                retained=rest_of(d,ps)
                consumed_w=budget_w/prod(price_rows[q] for q in retained)
                gain[r]=Fraction(r+1,r)*price_rows[r]/consumed_w
            # Sort by absolute gain for earlier covering of complete suffixes.
            win.sort(key=lambda row:max(gain[row[0]],1/gain[row[0]]),reverse=True)
            suffix=[Fraction(1)]*(1+len(win))
            for j in reversed(range(len(win))):
                suffix[j]=suffix[j+1]*max(1,gain[win[j][0]])
            counts['distinct_price_rows']+=len(price_rows)
        # Items may be skipped; the chosen odd parts must divide D jointly.
        # Charge the exact rational product against the original target to
        # discard any subset already exceeding its available Euler ratio.
        def subsets(j,remain,chosen,av,lhs,rhs,bound):
            if exchange:
                counts['partial_subset_bounds']+=1
                if bound*suffix[j]<need:
                    counts['bulk_exclusions']+=1
                    counts['potential_masks_excluded']+=2**(len(win)-j)
                    return
            if j==len(win):
                if not chosen and T>U:
                    counts['empty_beyond_cutoff']+=1;return
                assert v+av<=sh.g.HUGE
                counts['subsets']+=1
                counts['subsets_size_'+str(len(chosen))]+=1
                rest=rest_of(D//remain,ps)
                assert (D//remain)*prod(rest)==D
                outs.append(((tuple(reversed(chosen))+rest,v+av,T),dep+1))
                return
            r,a,d=win[j]
            subsets(j+1,remain,chosen,av,lhs,rhs,bound)
            if remain%d:
                counts['budget_conflict']+=1;return
            if lhs*r<=rhs*(r+1):
                counts['abundance_conflict']+=1;return
            subsets(j+1,remain//d,chosen+(r,),av+a,lhs*r,rhs*(r+1),bound*gain[r] if exchange else None)
        subsets(0,D,(),0,9*D,1<<v,cap0 if exchange else None)
        maxima['child_subsets']=max(maxima['child_subsets'],len(outs))
        stack.extend(reversed(outs))
    return dict(root=label,width=width,exchange=exchange,counts=dict(counts),maxima=dict(maxima),
                window_arities=dict(sorted(intervals.items())),frontier=dict(Counter(frontier)),
                seconds=round(time.monotonic()-begin,3),official_checked=False)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--root',required=True,choices=sh.ROOTS)
    p.add_argument('--width',default=2,type=int)
    p.add_argument('--limit',type=int,default=200000)
    p.add_argument('--seconds',type=int,default=90)
    p.add_argument('--exchange',action='store_true')
    a=p.parse_args()
    r=solve(a.root,a.width,a.limit,a.seconds,a.exchange)
    print(json.dumps(r),flush=True)
    (Path(__file__).resolve().parent/f'terminal-window-{a.root}-{a.width}{"-exchange" if a.exchange else ""}.json').write_text(json.dumps(r,indent=2)+'\n')
