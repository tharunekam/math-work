"""Check a necessary native-host selection under one frozen direction-41 condition."""
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from struct import Struct
import json
import sys

N=2187
RECORD=Struct("<BH"+"HH"*13)
ROSTER_SHA="1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"

def add(x,y):
    return sum((x//3**i+y//3**i)%3*(3**i) for i in range(7))

def common_ok(geometry,short,other,other_short):
    shared=geometry & other
    return shared==0 or (shared & (shared-1)==0 and shared & short & other_short !=0)

def rows(path):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()==ROSTER_SHA and len(raw)==59984*RECORD.size
    for support,number,*table in RECORD.iter_unpack(raw):
        yield support,number,tuple(zip(table[::2],table[1::2]))

def gather(path,mask,initial_mask,t):
    neg=lambda d:add(d,d)
    rep=lambda d:min(d,neg(d))
    fixed={41,rep(add(t,41)),rep(add(t,neg(41)))}
    groups=[{} for _ in range(36)]
    loose=[0]*36
    single=[0]*36
    rejected=[]
    for sup,number,cells in rows(path):
        if any(d in fixed and v!=t for d,v in cells):continue
        address=[d*N+v for d,v in cells]
        if any(initial_mask[i>>3]>>(i&7)&1 for i in address):continue
        loose[sup]+=1
        hit=next((j for j,i in enumerate(address) if mask[i>>3]>>(i&7)&1),None)
        if hit is not None:
            rejected.append([sup,number,*cells[hit]])
            continue
        single[sup]+=1
        geom=sum(1<<d for d,v in cells);short=sum(1<<d for d,v in cells if v==0)
        key=(geom,short)
        if key not in groups[sup]:groups[sup][key]=[number,0]
        record=groups[sup][key];record[0]=min(record[0],number);record[1]+=1
    compact=[sorted([(m,h,n,k) for (m,h),(n,k) in box.items()], key=lambda r:r[2]) for box in groups]
    return compact,loose,single,rejected

def constraints(groups,dom):
    # Whole geometries can often be handled together. If no disjoint target
    # geometry exists, record all usable single common short directions.
    active=[]
    for s,g in enumerate(groups):
        geom={}
        for j,(m,h,n,k) in enumerate(g):
            if dom[s]>>j&1:geom[m]=geom.get(m,0)|h
        active.append(geom)
    requirements=[]
    for s,g in enumerate(groups):
        table={}
        for m,shorts in active[s].items():
            needed=[]
            for q,other in enumerate(active):
                if q==s:continue
                allowed=0;disjoint=False
                for v,h in other.items():
                    share=m&v
                    if not share:disjoint=True;break
                    if not share&(share-1) and share&h:allowed|=share
                if not disjoint:needed.append((q,allowed))
            table[m]=needed
        requirements.append(table)
    return requirements

def arc_consistency(groups):
    domain=[(1<<len(g))-1 for g in groups]
    waves=[]
    while all(domain):
        needs=constraints(groups,domain);removed=[];new=domain.copy()
        for s,g in enumerate(groups):
            for i,(m,h,first,count) in enumerate(g):
                if not domain[s]>>i&1:continue
                fail=next((q for q,axes in needs[s][m] if not axes&h),None)
                if fail is not None:
                    removed.append([s,first,count,fail])
                    new[s] &= ~(1<<i)
        if not removed:break
        waves.append(removed);domain=new
    return domain,waves

def choose(groups,domain,stack,budget):
    @lru_cache(maxsize=2048)
    def successors(s,i,q):
        m,h,_,_=groups[s][i]
        return sum(1<<j for j,(n,k,_,_) in enumerate(groups[q]) if common_ok(m,h,n,k))
    def select(dom,assigned):
        return min((s for s in range(36) if s not in assigned),key=lambda s:(dom[s].bit_count(),s))
    def narrow(dom,assigned,s,i):
        if not (dom[s]>>i)&1:return None
        result=dom.copy();result[s]=1<<i
        for q in range(36):
            if q!=s and q not in assigned:
                result[q]&=successors(s,i,q)
                if not result[q]:return None
        return result
    # One saved frame per depth. Last tried candidate is never retried.
    path=[];doms=[list(domain)];assigned={}
    for state in stack[:-1]:
        s,last=state
        assert s==select(doms[-1],assigned) and last>=0
        nxt=narrow(doms[-1],assigned,s,last)
        assert nxt is not None
        doms.append(nxt);assigned[s]=last;path.append([s,last])
    if stack:
        s,last=stack[-1];assert s==select(doms[-1],assigned);path.append([s,last])
    else:path.append([select(doms[-1],assigned),-1])
    nodes=0
    while path and nodes<budget:
        s,last=path[-1];left=doms[-1][s] & ~((1<<(last+1))-1)
        if not left:
            path.pop()
            if path:
                doms.pop();assigned.pop(path[-1][0])
            continue
        bit=left&-left;i=bit.bit_length()-1
        path[-1][1]=i;nodes+=1
        nxt=narrow(doms[-1],assigned,s,i)
        if nxt is None:continue
        assigned[s]=i
        if len(assigned)==36:return "compatible-native-selection",[[k,groups[k][assigned[k]][2]] for k in range(36)],nodes,None
        doms.append(nxt);path.append([select(nxt,assigned),-1])
    if not path:return "necessary-native-domain-exhausted",[],nodes,None
    return "bounded-open",[],nodes,path

def verify_selection(path,mask,t,witness):
    assert len(witness)==36 and [v[0] for v in witness]==list(range(36))
    chosen=dict(witness); tables={}
    for s,number,table in rows(path):
        if chosen[s]==number:tables[s]=dict(table)
    assert len(tables)==36
    neg=lambda x:add(x,x);fixed={41,min(add(t,41),neg(add(t,41))),min(add(t,neg(41)),neg(add(t,neg(41))))}
    total={}
    for s in range(36):
        for d,v in tables[s].items():
            i=d*N+v;assert not(mask[i//8]>>(i%8)&1) and (d not in fixed or v==t)
            assert total.setdefault(d,v)==v
        for j in range(s):
            both=tables[s].keys()&tables[j].keys()
            assert len(both)<=1 and all(tables[s][d]==tables[j][d]==0 for d in both)
    return len(total)

def main():
    work=Path(sys.argv[1]);bank=Path(sys.argv[2]);t=int(sys.argv[3]);target=Path(sys.argv[4])
    budget=int(sys.argv[5]);assert 1<=budget<=200000
    full=(work/f"projected-plane-{t}.bin").read_bytes();delta=(work/f"projected-new-{t}.bin").read_bytes()
    assert len(full)==len(delta)==597872
    start=bytes(b^d for b,d in zip(full,delta))
    groups,loose,single,pruned=gather(bank,full,start,t)
    domain,waves=arc_consistency(groups)
    final=[sum(n for j,(_,_,_,n) in enumerate(g) if domain[s]>>j&1) for s,g in enumerate(groups)]
    prior=json.loads(Path(sys.argv[6]).read_text()) if len(sys.argv)>6 else None
    if prior:
        assert prior["assumption"]==[41,t] and prior["mask_sha256"]==sha256(full).hexdigest() and prior["status"]=="bounded-open"
    if all(final):
        status,witness,used,frontier=choose(groups,domain,prior["frontier"] if prior else [],budget)
    else:
        status,witness,used,frontier="empty-necessary-native-support",[],0,None
    directions=verify_selection(bank,full,t,witness) if witness else 0
    receipt={"specimen":323,"assumption":[41,t],"roster_sha256":ROSTER_SHA,"mask_sha256":sha256(full).hexdigest(),"first_closure":loose,"after_gluing":single,"removed_by_gluing":pruned,"overlap_arc_waves":waves,"after_overlap":final,"status":status,"native_rows":witness,"assigned_native_directions":directions,"all_pair_intersections_checked":630 if witness else 0,"nodes_this_segment":used,"nodes_total":used+(prior["nodes_total"] if prior else 0),"frontier":frontier}
    target.write_text(json.dumps(receipt,separators=(",",":"))+"\n")
    print(t,status,"native rows removed by gluing",len(pruned),"after shared-short consistency",sum(final),"search nodes",used,"assigned directions",directions,flush=True)
if __name__=="__main__":main()
