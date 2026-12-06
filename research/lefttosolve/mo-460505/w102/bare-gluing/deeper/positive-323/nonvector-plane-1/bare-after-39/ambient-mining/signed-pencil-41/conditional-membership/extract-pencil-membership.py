"""Extract short conditional incidence proofs using only certified classes and signed lines."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import numpy as np

N=2187
BASE_FLAGS="6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea"
CLASSES="ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93"

def read_checked(path,digest):
    b=Path(path).read_bytes()
    assert hashlib.sha256(b).hexdigest()==digest
    return b

def add_slow(x,y):
    result=0
    for i in range(7):
        m=3**i
        result+=m*((x//m+y//m)%3)
    return result

def main(translation_test=None):
    ap=argparse.ArgumentParser()
    ap.add_argument("flags");ap.add_argument("classes");ap.add_argument("original")
    ap.add_argument("out",type=Path);ap.add_argument("totals",nargs="+",type=int)
    a=ap.parse_args()
    fl=np.frombuffer(read_checked(a.flags,BASE_FLAGS),dtype=np.uint8)
    ids=np.frombuffer(read_checked(a.classes,CLASSES),dtype='<i4')
    assert len(ids)==len(fl)==N*3481 and np.all(ids[ids]==ids)
    kinds=np.zeros(len(fl),dtype=np.uint8)
    np.bitwise_or.at(kinds,ids,fl)
    assert not np.any(kinds==3)
    original={int(x):int(y) for x,y in map(str.split,Path(a.original).read_text().splitlines())}
    assert len(original)==109
    sort=np.argsort(ids,kind="stable");ordered=ids[sort]
    bare=np.flatnonzero(fl==1).tolist()
    exemplar={int(ids[cell]):int(cell) for cell in np.flatnonzero(fl)}
    low=[[add_slow(x,y) for y in range(81)] for x in range(81)]
    def add(x,y):
        return low[x%81][y%81]+81*low[x//81][y//81]
    neg=[add(i,i) for i in range(N)]
    def sub(x,y):
        return add(x,neg[y])
    def rep(x):
        return min(x,neg[x])
    def axis(x,y):
        return rep(sub(x,y))

    def solve(t):
        arms=sorted({41,rep(add(41,t)),rep(sub(41,t))})
        signed=dict(original)
        for d in arms: assert signed.setdefault(d,t)==t
        parent,known_pos,known_neg={},{},{}
        edges=[]; graph=collections.defaultdict(list)
        membership={}; forced=[]
        def root(key):
            if key not in parent:
                parent[key]=key
                if kinds[key]==1: known_pos[key]=key
                if kinds[key]==2: known_neg[key]=key
            while key!=parent[key]:
                parent[key]=parent[parent[key]];key=parent[key]
            return key
        def lines(cell,ds):
            f,x=divmod(cell,N);off=f*N
            for d in ds:
                total=signed[d]
                for delta in (d,neg[d]):
                    y=add(x,delta); z=sub(total,add(x,y))
                    if y>=z:continue
                    u,v=int(ids[off+y]),int(ids[off+z]); ru,rv=root(u),root(v)
                    if ru==rv:continue
                    e=len(edges)
                    edges.append([f,x,y,z,d,total])
                    graph[u].append((v,e));graph[v].append((u,e));parent[rv]=ru
                    if known_pos.get(ru) is None and rv in known_pos:known_pos[ru]=known_pos[rv]
                    if known_neg.get(ru) is None and rv in known_neg:known_neg[ru]=known_neg[rv]
                    if ru in known_pos and ru in known_neg:return known_pos[ru],known_neg[ru]
            return None
        def support(claims=(),pair=None):
            used=set()
            def path(u,v,limit):
                if u==v:return []
                todo=collections.deque([u]);back={u:None}
                while todo and v not in back:
                    b=todo.popleft()
                    for k,i in graph[b]:
                        if i<limit and k not in back:
                            back[k]=(b,i);todo.append(k)
                assert v in back
                result=[]
                while v!=u:
                    v,i=back[v];result.append(i)
                return result
            stack=path(pair[0],pair[1],len(edges)) if pair else []
            for cell,flag in claims:
                k=int(ids[cell]); rr=root(k)
                cache=known_pos if flag==1 else known_neg
                assert rr in cache
                stack.extend(path(k,cache[rr],len(edges)))
            while stack:
                e=stack.pop()
                if e in used:continue
                used.add(e)
                f,x,*_=edges[e]; k=int(ids[f*N+x])
                if kinds[k]!=1:
                    positive,w=membership[k]
                    assert w<=e
                    stack.extend(path(k,positive,w))
            return [edges[i] for i in sorted(used)]
        def extract(pair):
            return {"assumption":[41,t],"endpoints":[exemplar[pair[0]],exemplar[pair[1]]],
                    "steps":support(pair=pair),"full_merges":len(edges),"additional_members":len(forced)}
        for cell in bare:
            conflict=lines(cell,arms)
            if conflict:return extract(conflict)
        while True:
            newly=[]
            for k in list(parent):
                u=root(k)
                if kinds[k] or k in membership or u not in known_pos:continue
                membership[k]=(known_pos[u],len(edges))
                lo,hi=np.searchsorted(ordered,[k,k+1])
                newly.extend(sort[lo:hi].tolist())
            if not newly:
                if translation_test is not None:
                    def status(cell):
                        r=root(int(ids[cell]))
                        return (1 if r in known_pos else 0)|(2 if r in known_neg else 0)
                    result=translation_test(bare,forced,status,signed,add,sub,axis)
                    if result:
                        record,claims=result
                        return {"assumption":[41,t],"translated_planes":record,"steps":support(claims),
                                "full_merges":len(edges),"additional_members":len(forced)}
                return {"assumption":[41,t],"open":True,"full_merges":len(edges),
                        "additional_members":len(forced)}
            forced.extend(newly)
            for cell in newly:
                for ds in [arms,original]:
                    conflict=lines(cell,ds)
                    if conflict:return extract(conflict)
    rows=[]
    for t in a.totals:
        row=solve(t);rows.append(row);print(t,len(row.get("steps",[])),row.get("open",False),flush=True)
    a.out.write_text(json.dumps({"flags_sha256":BASE_FLAGS,"classes_sha256":CLASSES,"rows":rows},separators=(',',':'))+'\n')
if __name__=="__main__": main()
