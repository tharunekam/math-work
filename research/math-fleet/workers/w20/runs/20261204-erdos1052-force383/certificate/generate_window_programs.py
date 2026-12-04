"""Emit and independently replay preorder endpoint programs for window erasure.

A zero checks the ordinary direct leaf. A positive instruction computes
windowChildren at T=instruction-1 and replaces the current pending state by
all its returned children. Empty ordinary branches encode T=0.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from math import prod
import hashlib
import json
import sys
import time

HERE=Path(__file__).resolve().parent
MATH=HERE.parent/'mathematics'
sys.path.insert(0,str(MATH))
import singleton_half_search as sh
from audit_linear_caps import S,cd,price,prime_floor,pure

OUT=HERE/'window-plans'


def residual(d,ps):
    spent=[];rest=[]
    for q in ps:
        if q>1 and d%q==0:
            spent.append(q);d//=q
        else:rest.append(q)
    assert d==1
    return spent,tuple(rest)


def choices(s):
    num,den=sh.ratio(s)
    kids,err=sh.children(s,num,den,sh.Stats())
    assert not err
    return [(r,c[1]-s[1],(r+1)>>(c[1]-s[1])) for r,c in kids]


def cutoff(s):
    num,den=sh.ratio(s)
    c=2*len(s[0])+4
    assert num>den
    return c*den//(num-den)+c


def pick_T(s,rows):
    if not rows:return 0
    m=min(r for r,a,d in rows);D=prod(s[0]);T=min(cutoff(s)+1,32*m)
    for r,a,d in rows:
        if 2*r-1>=T:continue
        for k in range(1,1+T//(2*r)):
            i=2*k*r-1
            if i>=T:break
            if k<m and (D//d)%(k//(k&-k)):continue
            if not sh.g.composite(i):
                T=i;break
    return T


def children(s,T,rows):
    ps,v,N=s
    U=cutoff(s)
    if not rows:return []
    m=min(r for r,a,d in rows)
    assert m<T<=U+1
    D=prod(ps);tm=min(ps,default=1);num,den=sh.ratio(s);need=Fraction(num,den)
    win=[(r,a,d) for r,a,d in rows if r<T]
    if T>=2*m:
        for r,a,d in win:
            for k in range(1,T//(2*r)+1):
                i=2*k*r-1
                if i<T:
                    assert sh.g.composite(i) or (k<m and D%(d*(k//(k&-k)))!=0)
    assert len({r for r,a,d in win})==len(win)
    @lru_cache(None)
    def weight(q):
        return Fraction(max(price(prime_floor(q,T)),S+cd(S,max(T,2*q*tm-1)-1)),S)
    weighted=[]
    for r,a,d in win:
        spent,_=residual(d,ps)
        g=Fraction(r+1,r)*weight(r)/prod(weight(q) for q in spent)
        weighted.append((r,a,d,g))
    weighted.sort(key=lambda x:(-max(x[3],1/x[3]), x[0]))
    suffix=[Fraction(1)]*(len(weighted)+1)
    for j in reversed(range(len(weighted))):
        suffix[j]=max(1,weighted[j][3])*suffix[j+1]
    results=[]
    def sweep(j,rem,chosen,add,lhs,rhs,cap):
        if cap*suffix[j]<need:return
        if j==len(weighted):
            if not chosen and U<T:return
            _,rest=residual(D//rem,ps)
            assert rem>0 and (D//rem)*prod(rest)==D and prod(rest)==rem and v+add<=sh.g.HUGE
            results.append((chosen+rest,v+add,T))
            return
        r,a,d,g=weighted[j]
        sweep(j+1,rem,chosen,add,lhs,rhs,cap)
        if rem%d==0 and rhs*(r+1)<lhs*r:
            sweep(j+1,rem//d,(r,)+chosen,add+a,lhs*r,rhs*(r+1),cap*g)
    init=prod(weight(q) for q in ps)*Fraction(pure(T),S)
    sweep(0,D,(),0,9*D,1<<v,init)
    return results


def program(root, supplied=None):
    stack=[(root,0,None)];code=[];branches=[];states=[];parents=[];arities=[];depths=[]
    while stack:
        s,depth,parent=stack.pop();idx=len(code)
        states.append(s);depths.append(depth);parents.append(parent)
        if supplied is None:
            if sh.singleton_half(s,*sh.ratio(s)):op=0;rows=[]
            else:rows=choices(s);op=pick_T(s,rows)+1
        else:
            op=supplied[idx]
            if op==0:
                assert sh.singleton_half(s,*sh.ratio(s));rows=[]
            else:rows=choices(s)
        code.append(op)
        if op==0: arities.append(0);continue
        kids=children(s,op-1,rows);arities.append(len(kids));branches.append(idx)
        stack.extend((t,depth+1,idx) for t in reversed(kids))
    if supplied is not None:assert len(code)==len(supplied)
    return code,states,parents,arities,depths


def main():
    OUT.mkdir(exist_ok=True)
    rows=[]
    for name,(_,root) in sh.ROOTS.items():
        start=time.monotonic()
        code,states,parents,arities,depths=program(root)
        replay=program(root,code)
        assert replay==(code,states,parents,arities,depths)
        exp=json.loads((MATH/f'terminal-window-{name}-32-exchange.json').read_text())
        assert len(code)==exp['counts']['visited'] and sum(op>0 for op in code)==exp['counts']['branches']
        raw=json.dumps(code,separators=(',',':')).encode()
        (OUT/f'{name}.ops.json').write_bytes(raw)
        sizes=[1]*len(code)
        for i in reversed(range(1,len(code))):sizes[parents[i]]+=sizes[i]
        examples={}
        for target in [1,5,32,104,256,512]:
            idx=min((i for i,op in enumerate(code) if op>0),key=lambda i:(abs(sizes[i]-target),i))
            examples[str(target)]={'index':idx,'length':sizes[idx],'state':states[idx],
                'opcodes':code[idx:idx+sizes[idx]] if target<=32 else None}
        item={'root':name,'nodes':len(code),'branches':sum(x>0 for x in code),'max_depth':max(depths),
              'max_arity':max(arities),'text_bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
              'replay_seconds':round(time.monotonic()-start,3),'examples':examples}
        rows.append(item);print(name,len(code),item['branches'],len(raw),item['sha256'],flush=True)
    (OUT/'manifest.json').write_text(json.dumps({'arithmetic':'exact Python rationals, generated then replayed',
        'kernel_verified':False,'runs':rows},indent=2)+'\n')


if __name__=='__main__':main()
