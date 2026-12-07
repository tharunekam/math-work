from itertools import permutations
from math import gcd
from functools import lru_cache
import json
W=360360
P=(2,3,5,7,11,13)
M=(8,9,5,7,11,13)
J=(1,2,3,4,5,6,8,9,10,12,18,20,24)
# Slots (coefficient of l^a in e+1, power a). First is distinguished.
patterns=[((2,3),),((2,2),(1,1)),((2,1),(1,2)),((2,1),(1,1),(1,1)),((2,0),(1,3)),((2,0),(1,2),(1,1)),((2,0),(1,1),(1,1),(1,1))]
@lru_cache(None)
def assignments(s,pat):
    # Encode free primes by 0. Deduplicate repeated equal even slots.
    out=set()
    for inds in permutations(range(len(pat)),len(s)):
        v=[0]*len(pat)
        for i,p in zip(inds,s):v[i]=p
        # even slots with identical exponent can be permuted
        if any(pat[i]==pat[i+1] and v[i]>v[i+1] for i in range(1,len(pat)-1)):continue
        out.add(tuple(v))
    return sorted(out)
@lru_cache(None)
def unit_products(m,es):
    vals={1}
    for e in es:
        vals={x*pow(y,e,m)%m for x in vals for y in range(m) if gcd(y,m)==1}
    return vals

def possible(l,pat,ps):
    # l is a positive representative >13; l itself may be assigned, marked -1.
    E=[c*l**a-1 for c,a in pat]
    for m in M:
        r=2*(1-pow(l,3,m))%m
        v=1; es=[]
        for p,e in zip(ps,E):
            if p: v=v*pow(l if p==-1 else p,e,m)%m
            else: es.append(e% (m-1 if m not in (8,9) else 4 if m==8 else 6))
        if not any(v*u%m==r for u in unit_products(m,tuple(es))):return False
    return True

def main():
    counts={}; examples={}; by_l={}; classes={k:0 for k in ('units','mod4_pass','wheel','fermat_pass','fixed_wheel','fixed_fermat','l_divides_r','l_not_divides_r')}
    fixed=[]
    for a in range(W):
        if gcd(a,W)!=1:continue
        classes['units']+=1
        l=a+W
        if l%4!=1:continue
        classes['mod4_pass']+=1
        s=tuple(p for p in P if (2*(l**3-1))%p==0)
        raw=set(); final=set(); types=set()
        for i,pat in enumerate(patterns):
            if len(s)>len(pat):continue
            for ps in assignments(s,tuple(pat)):
                if not possible(l,pat,ps):continue
                raw.add((i,ps))
                # l does not divide r; q fixed in a forbidden Fermat shift
                if not ps[0] or ps[0]-2 not in J:
                    final.add((i,ps,'unit')); types.add('l_not_divides_r')
                    if all(ps):fixed.append([a,i,list(ps)])
                # exact alternative l divides r: one free prime equals l
                for z,p in enumerate(ps):
                    if p:continue
                    xs=list(ps);xs[z]=-1
                    if possible(l,pat,tuple(xs)):
                        final.add((i,tuple(xs),'divides'));types.add('l_divides_r')
        if raw:classes['wheel']+=1
        if any(all(ps) for i,ps in raw):classes['fixed_wheel']+=1
        if final:classes['fermat_pass']+=1
        if any(all(ps) and mode=='unit' for i,ps,mode in final):classes['fixed_fermat']+=1
        for t in types:classes[t]+=1
        for i,ps,mode in final:
            key=f'{i}:{",".join(map(str,ps))}:{mode}'
            counts[key]=counts.get(key,0)+1;examples.setdefault(key,a)
        if final:by_l[a]=len(final)
    print(json.dumps({'classes':classes,'patterns':[{ 'id':k,'count':counts[k],'seed':examples[k]} for k in sorted(counts)],'fixed_fermat':fixed[:20],'fixed_fermat_rows':len(fixed)},sort_keys=True,separators=(',',':')))
if __name__=='__main__':main()
