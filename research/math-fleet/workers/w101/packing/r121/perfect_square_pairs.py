"""Test exact oblong prefixes on two perfect squared-square networks."""
import argparse,json,re
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from urllib.request import urlopen
from bouwkamp import decode
from half_squares import JANDHYALA
from joint_networks import prepare,ranges,interval_match,check_boards,pair_sides
from lift import axis_segments

DIGEST={"21":"0f3bbd1c048233f81ecab06dbe316313b359bfa0608a490f24105542ef60ee19","22":"f6784a7c5d780dc6dea77f3c9b99c9c29c60ee70aced06fa39f00679a497a4fc","23":"a6dd2e84c813961abbc7158de08d220113cc69d6e2ba69f14a887d8e5d0d91e3","24":"efce7764d532d24cf06db8fa569224c729a90a399b33f71c147f41d7bb18efb3","25":"f280473813828dd727be77aef17e9571f891b55e09c9ce0ef3de507ea0ae0da6","26":"69393e99cfb5d2f0fadf27ba1a4c0559651bd41252b18c8a0b3635bcc121aba6"}

def release_networks(free):
    groups=defaultdict(list)
    for order in range(21,27):
        raw=urlopen(JANDHYALA+'ref/bk'+str(order)+'.txt',timeout=45).read()
        assert sha256(raw).hexdigest()==DIGEST[str(order)]
        for index,line in enumerate(raw.decode().splitlines()):
            if not line.strip():continue
            code=re.search(r'\(.*',line).group(0)
            side=sum(map(int,code.lstrip('(').split(')')[0].split(',')))
            _,_,_,base=decode(f'Order {order}, {side} by {side}: {code}')
            variants=[('global',base)]
            if free:
                for xsplit,ysplit in ((False,False),(True,False),(False,True),(True,True)):
                    X,_=axis_segments(side,base,0,xsplit);Y,_=axis_segments(side,base,1,ysplit)
                    # Independent cut classes are encoded by consecutive indices.
                    # Only the incidence, not these artificial distances, is used.
                    synthetic=[(k,X[2*j],Y[2*j],X[2*j+1]-X[2*j],Y[2*j+1]-Y[2*j])
                               for j,(k,*_) in enumerate(base)]
                    variants.append((f'free{int(xsplit)}{int(ysplit)}',synthetic))
            seen=set()
            for kind,g in variants:
                T=prepare(g)
                if T is None:continue
                canonical=tuple(T[0])
                if canonical in seen:continue
                seen.add(canonical)
                groups[order].append((index,kind,T))
    return groups

def run(low,high,free,max_models,ms):
    networks=release_networks(free)
    print(json.dumps({'networks':{o:len(rs) for o,rs in networks.items()},'free':free}),flush=True)
    @lru_cache(None)
    def eligible(order,s,n):
        out=[]
        for index,kind,T in networks[order]:
            bounds=ranges(T,s,n);support=0
            if any(h<l for l,h in bounds):continue
            for l,h in bounds:support|=((1<<(h-l+1))-1)<<(l-1)
            if support.bit_count()>=order:out.append((index,kind,T,bounds,support))
        return out
    for n in range(low,high+1):
        full=(1<<n)-1
        for s,t in pair_sides(n):
            if s>t or (n,s,t)==(51,126,176):continue
            stats=Counter();samples=[]
            for first in range(21,27):
                second=n-first
                if second not in networks or (s==t and first>second):continue
                left=eligible(first,s,n);right=eligible(second,t,n)
                for i,ka,A,aa,ma in left:
                    for j,kb,B,bb,mb in right:
                        if s==t and first==second and (j,kb)<(i,ka):continue
                        stats['screened']+=1
                        if (ma|mb)!=full:continue
                        stats['union']+=1
                        if not interval_match(aa+bb,n):continue
                        stats['matched']+=1
                        if stats['solved']>=max_models:continue
                        if stats['solved']%25==0:print('checking',n,s,t,dict(stats),flush=True)
                        stats['solved']+=1
                        st,w=check_boards([(A,s),(B,t)],n,ms,free_cuts=(free and (ka!='global' or kb!='global')))
                        stats[st]+=1
                        if len(samples)<20:samples.append([first,i,ka,second,j,kb,st])
                        if w:
                            print(json.dumps({'n':n,'squares':w}),flush=True);return
            print(json.dumps({'n':n,'sides':[s,t],'counts':stats,'sample':samples}),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--from-n',type=int,default=48);p.add_argument('--to-n',type=int,default=52)
    p.add_argument('--free',action='store_true');p.add_argument('--models-per-split',type=int,default=100)
    p.add_argument('--ms',type=int,default=2000);a=p.parse_args()
    run(a.from_n,a.to_n,a.free,a.models_per_split,a.ms)
