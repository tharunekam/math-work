from collections import defaultdict,Counter
from functools import reduce
from math import gcd,lcm
from port_filter import Q,M,fixed,fronts,valid
import sys
def rows(es,graph,desired):
    opts=defaultdict(list)
    for a,b in es: opts[abs(b-a)].append((a,b))
    w=lcm(*opts);nums={d:w//d for d in opts};ds=list(opts);order=[]
    while len(ds)>1:
        def key(d):
            g=reduce(gcd,(nums[e] for e in ds if e!=d))
            return g//gcd(g,nums[d]),nums[d]
        d=max(ds,key=key);order.append(d);ds.remove(d)
    ds=order+ds
    p=len(ds);g=[0]*(p+1);mn=[0]*(p+1);mx=[0]*(p+1)
    for i in reversed(range(p)):
        d=ds[i];g[i]=gcd(g[i+1],nums[d])
        vals=[w//(b-a) for a,b in opts[d]]+[0]
        mn[i]=mn[i+1]+min(vals);mx[i]=mx[i+1]+max(vals)
    part=[]
    def go(i,total):
        if not mn[i]<=-total<=mx[i] or (g[i] and total%g[i]):return
        if i==p:
            if valid(graph|dict(part),desired):yield tuple(part)
            return
        yield from go(i+1,total)
        for a,b in opts[ds[i]]:
            part.append((a,b));yield from go(i+1,total+w//(b-a));part.pop()
    return list(go(0,0))
RAW={}
def check(C,s,z,search=False):
    slots,front=fronts(C)
    desired={('s',2):('e',0),('s',4):('e',1),('s',10):('e',10),('s',11):('e',11),('s',12):('e',4),('s',13):('e',12)}
    motif=fixed(s);graph=front|dict(motif)|{z:('e',0)}
    if not valid(graph,desired):return 'fixed_incompatible'
    os=slots[0]-set(dict(motif))-{z};ins=slots[1]-{b for a,b in motif}
    assert len(os)==len(ins)
    grouped=defaultdict(list)
    for a in os:
        for b in ins:
            if a!=b and valid(graph|{a:b},desired):grouped[a+b].append((a,b))
    if C not in RAW:
        incoming,outgoing=slots[1],slots[0]
        raw_groups=defaultdict(list)
        for a in outgoing:
            for b in incoming:
                if a!=b:raw_groups[a+b].append((a,b))
        RAW[C]={S:rows(es,{}, {}) for S,es in raw_groups.items()}
    available={e for es in grouped.values() for e in es}
    tables={S:[r for r in alts if all(e in available for e in r)] for S,alts in RAW[C].items()}
    explored=[0]
    def simplify(tables,forced,mandatory_in):
      explored[0]+=1
      while True:
        options_out=defaultdict(set);options_in=defaultdict(set)
        extra={}
        for S,alts in tables.items():
            keep=[];required={(a,b) for a,b in forced.items() if a+b==S}
            for row in alts:
                if any((a in forced and forced[a]!=b) or (b in mandatory_in and mandatory_in[b]!=a) for a,b in row):continue
                if not required.issubset(row):continue
                if not valid(graph|forced|dict(row),desired):continue
                keep.append(row)
                for a,b in row:options_out[a].add(b);options_in[b].add(a)
            if not keep:return 'pole_contradiction'
            tables[S]=keep
            common=set(keep[0])
            for row in keep[1:]:common.intersection_update(row)
            extra.update(common)
        if any(not options_out[a] for a in os) or any(not options_in[b] for b in ins):return 'slot_contradiction'
        proposed=list(extra.items())+[(a,next(iter(opts))) for a,opts in options_out.items() if len(opts)==1]+[(next(iter(opts)),b) for b,opts in options_in.items() if len(opts)==1]
        size=len(forced)
        for a,b in proposed:
            if (a in forced and forced[a]!=b) or (b in mandatory_in and mandatory_in[b]!=a):return 'degree_contradiction'
            forced[a]=b;mandatory_in[b]=a
        if not valid(graph|forced,desired):return 'port_contradiction'
        if len(forced)==len(os):return 'unique_candidate:'+str(sorted(forced.items()))
        if len(forced)==size:
            if not search:return 'survives'
            candidates=[[(a,b) for b in opts] for a,opts in options_out.items() if a not in forced]+[[(a,b) for a in opts] for b,opts in options_in.items() if b not in mandatory_in]
            for a,b in sorted(min(candidates,key=len)):
                result=simplify(tables.copy(),forced|{a:b},mandatory_in|{b:a})
                if result.startswith('unique_candidate'):return result
            return 'exhausted'
    outcome=simplify(tables,{}, {})
    return (outcome,explored[0]) if search else outcome
if __name__=='__main__':
    from time import monotonic
    import json
    for C in range(int(sys.argv[1]),int(sys.argv[2])+1):
        t=monotonic();sl,_=fronts(C);roof=max(set.union(*sl));cnt=Counter();n=0;states=0;largest=0;survivors=[]
        for s in range(roof-19):
            motif=fixed(s)
            if s%2!=C%2 or not all((not isinstance(a,int) or a in sl[0]) and (not isinstance(b,int) or b in sl[1]) for a,b in motif):continue
            for z in sorted(sl[0]-set(dict(motif))):
                if z%2!=C%2:continue
                chunk=check(C,s,z,False)
                res,k=chunk if isinstance(chunk,tuple) else (chunk,1)
                cnt[res]+=1;n+=1;states+=k;largest=max(largest,k)
                if res=='survives':
                    survivors.append((s,z))
                    if len(survivors)==1: print(json.dumps(dict(C=C,first=survivors[0])),flush=True)
                if res.startswith('unique_candidate'):
                    print('CAP',C,s,z,res,flush=True);sys.exit()
        print(json.dumps(dict(C=C,placements=n,survivors=survivors,outcome=cnt,seconds=round(monotonic()-t,3))),flush=True)
        RAW.clear()
