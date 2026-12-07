"""Extend a verified residue cover with unused prime rows and exact two-row repairs."""
from collections import Counter
from hashlib import sha256
import importlib.util, json, sys
from pathlib import Path

def load_match():
    p=Path(__file__).resolve().parent.parent / "cover-44717" / "match.py"
    spec=importlib.util.spec_from_file_location("w388_match",p)
    m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    return m

def base(data, m):
    N,x=data["center"],data["cutoff"]
    table=m.sieve(x)
    rows={p:(N-2*pow(5,-1,p))%p for p in range(2,x+1) if table[p] and p%5 in (2,3)}
    def site(p):
        return N+((p if p%5==2 else -p)-2)//5
    for p,q,r,e in data["moves"]:
        rows[p]=site(q)%p
        rows[q]=site(p)%q
        rows[r]=site(e)%r
    return rows

def profile(rows,lo,hi):
    hits=[[] for _ in range(hi-lo+1)]
    for p,a in rows.items():
        first=(a-lo)%p
        for i in range(first,len(hits),p):hits[i].append(p)
    assert all(hits)
    private={p:[] for p in rows}
    double=set()
    for i,ps in enumerate(hits,lo):
        if len(ps)==1: private[ps[0]].append(i)
        if len(ps)==2: double.add(frozenset(ps))
    return private,double

def extend(data,rounds=6000):
    rows=base(data,load_match())
    lo,hi=0,data['sites']-1
    shifts=[];stats=Counter()
    for step in range(rounds):
        # Consume consecutive free sites at both ends before spending a row.
        covers=lambda j:any((j-a)%p==0 for p,a in rows.items())
        while covers(lo-1):lo-=1;stats['existing']+=1
        while covers(hi+1):hi+=1;stats['existing']+=1
        private,double=profile(rows,lo,hi)
        free=[p for p,xs in private.items() if not xs]
        singles={qs[0]:p for p,qs in private.items() if len(qs)==1}
        if step==0 or step%50==0:
            print('step',step,'sites',hi-lo+1,'free',len(free),'singles',len(singles),'double',len(double),flush=True)
        ends=(lo-1,hi+1) if step%2==0 else (hi+1,lo-1)
        choice=None
        if free:
            # Keep the smaller/heavier available rows mobile for later.
            p=max(free);e=ends[0];choice=[(p,e%p)];stats['unused']+=1
        else:
            for e in ends:
                for s,p in singles.items():
                    # A new class modulo p covers both the endpoint and the old singleton of q.
                    for x in range(lo+(e-lo)%p,hi+1,p):
                        q=singles.get(x)
                        if q and p!=q and frozenset((p,q)) not in double:
                            choice=[(p,e%p),(q,s%q)];break
                    if choice:break
                if choice:break
            if choice:stats['two_row']+=1
        if not choice:break
        for p,a in choice:rows[p]=a
        shifts.append(choice)
    private,double=profile(rows,lo,hi)
    return {'cutoff':data['cutoff'],'lo':lo,'hi':hi,'sites':hi-lo+1,
            'stats':dict(stats),'shifts':shifts,'rows':[[p,rows[p]] for p in rows],
            'singletons':sum(len(s)==1 for s in private.values()),'double_pairs':len(double)}

if __name__=='__main__':
    result=extend(json.loads(Path(sys.argv[1]).read_text()))
    Path(sys.argv[2]).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if k not in ('shifts','rows')},flush=True)
