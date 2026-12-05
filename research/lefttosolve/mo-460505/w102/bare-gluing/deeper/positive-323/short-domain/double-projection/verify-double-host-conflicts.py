"""Build and replay literal membership conflicts in the two new double-host exclusions."""
import argparse
from array import array
from functools import lru_cache
import hashlib
import json
from pathlib import Path

N = 2187
F = 3481
FLAGS_HASH = "3c7f88b31be9584e871336e36e1127bdea042e7dfa35ea1968d0ba1fa31cff30"
GROUP_HASH = "04e4d157454b681a33b3f459e0d7e6a76da3b72e008f75b0f9b9257a86fc7075"
@lru_cache(None)
def smalladd(x, y):
    return (x+y)%3 + (3*smalladd(x//3,y//3) if x or y else 0)

def add(x,y):
    return smalladd(x%81,y%81)+81*smalladd(x//81,y//81)

neg = [add(x,x) for x in range(N)]
def sub(x,y):
    return add(x,neg[y])


def pencil_records(L,T,H,pts):
    """Create a deliberately small proof forest for off-line pencil membership."""
    owner = {}
    events = []
    def group(x):
        return owner.get(x, {x})
    def link(x,y,reason):
        a,b=group(x),group(y)
        if y in a: return
        assert x not in L and y not in L
        c=a|b
        for p in c: owner[p]=c
        events.append([x,y,reason])
    for l in L:
        for x in range(N):
            if x in L: continue
            s=T[sub(x,l)]
            if s>=0: link(x, sub(s,add(l,x)),[0,l])
    for f,P in enumerate(pts):
        for l in L:
            for x in P:
                shift=sub(l,x)
                transformed=sorted(add(u,shift) for u in P)
                on=[u for u in transformed if u in L]
                if len(on)<2: continue
                off=[u for u in transformed if u not in L]
                for z in off[1:]: link(off[0],z,[1,f,shift,*on[:2]])
    for j,h in enumerate(H):
        if all(z in h for z in L):
            off=sorted(h-set(L))
            for z in off[1:]:link(off[0],z,[2,j])
    while True:
        old=len(events)
        for B in set(map(frozenset,owner.values())):
            b=sorted(B)
            for i,x in enumerate(b):
                for y in b[:i]:
                    s=T[sub(x,y)]
                    if s>=0:
                        z=sub(s,add(x,y))
                        if z not in L:link(x,z,[3,y])
        if len(events)==old:break
    return owner,events


def replay_component(L,T,H,flags,edge):
    """Interpret an explicit sequence of at most 23 component joins."""
    cluster={}
    def members(x):return cluster.get(x,{x})
    for x,y,data in edge["events"]:
        rule,*v=data
        assert x!=y and x not in L and y not in L and y not in members(x)
        if rule==0:
            l,=v
            assert l in L and T[sub(l,x)]==add(l,add(x,y))
        elif rule==1:
            f,w,l,m=v
            assert l!=m and l in L and m in L
            assert all(flags[f*N+sub(z,w)]==1 for z in (x,y,l,m))
        elif rule==2:
            j,=v
            assert all(z in H[j] for z in (*L,x,y))
        else:
            assert rule==3
            z,=v
            assert x!=z and z in members(x) and T[sub(x,z)]==add(x,add(y,z))
        group=members(x)|members(y)
        for z in group:cluster[z]=group
    x,y=edge["shared_component"]
    assert y in members(x)


def solve(t,args,flags,K,pts,work,known):
    T=array('h',known);H=[]
    table_hashes=["1001cc96a6cd43a87f5163c1a079f73e972323c1fd8a382a0b60959847ea8d15",
                  {776:"f355fb58d10be637f2dccb3c8be89e14b2c78563b2925581f2825c209dab6201",1745:"16c73a6e074543f5447d1df9f353839437c6b0fe158263fff157449f98afd625"}[t]]
    for path,expected in zip((args.inputs/"first-1857.tsv",args.inputs/f"second-{t}.tsv"),table_hashes):
        assert hashlib.sha256(path.read_bytes()).hexdigest()==expected
        axis={0}
        for row in path.read_text().splitlines():
            x,s=map(int,row.split())
            assert T[x]<0 or T[x]==s
            T[x]=T[neg[x]]=s;axis.update((x,neg[x]))
        assert len(axis)==27 and all(add(a,b) in axis for a in axis for b in axis)
        H.append(axis)
    if work is None:
        if t==776:
            i,j=1008224,1009566
            edges=[[776,1,i,j,461,266,266,0,0,0]]
            start,end=(K[i],K[j]) if flags[i]==1 else (K[j],K[i])
        else:
            rows=[line.split() for line in (args.inputs/"trace-1745.txt").read_text().splitlines()]
            path=next(r for r in rows if r[0]=="path")
            start,end,n=map(int,path[1:]);edges=[list(map(int,r[1:])) for r in rows if r[0]=="edge"]
            assert len(edges)==n
        work={"case":t,"initial_positive_class":start,"terminal_exterior_class":end,"edges":[]}
        forests={}
        for d,rule,i,j,f,w,q,h,v,p in edges:
            L=[0,d,sub(T[d],d)]
            if d not in forests:forests[d]=pencil_records(L,T,H,pts)
            groups,events=forests[d]
            owners=[[f,w,q]] if rule==1 else [[f,w,q],[h,v,p]]
            pair=[add(i%N,w),add(j%N,w)] if rule==1 else [q,p]
            b=groups.get(pair[0],{pair[0]});assert pair[1] in b
            work["edges"].append(dict(d=d,rule=rule,cells=[i,j],owners=owners,
                 shared_component=pair,events=[e for e in events if e[0] in b]))
    assert work["case"]==t
    cursor=work["initial_positive_class"]
    assert flags[cursor]==1 and K[cursor]==cursor
    for e in work["edges"]:
        d=e["d"]; L=[0,d,sub(T[d],d)];assert T[d]>=0 and len(set(L))==3
        i,j=e["cells"]; data=e["owners"];pair=e["shared_component"]
        for f,w,q in data:
            assert q not in L and flags[f*N+sub(q,w)]==1
            assert sum(flags[f*N+sub(z,w)]==1 for z in L)>=2
        f,w,q=data[0]
        if e["rule"]==1:
            assert len(data)==1 and i//N==j//N==f and pair==[add(i%N,w),add(j%N,w)]
        else:
            assert e["rule"]==2 and len(data)==2
            h,v,p=data[1]
            assert pair==[q,p] and i//N==f and j//N==h and add(i%N,w)==add(j%N,v)
        replay_component(L,T,H,flags,e)
        assert cursor==K[i] or cursor==K[j]
        cursor=K[j] if cursor==K[i] else K[i]
    assert cursor==work["terminal_exterior_class"] and K[cursor]==cursor and flags[cursor]==2
    return work


def main():
    p=argparse.ArgumentParser();p.add_argument('inputs',type=Path);p.add_argument('geometry45',type=Path)
    p.add_argument('certificate',type=Path);p.add_argument('--generate',action='store_true');a=p.parse_args()
    flags=(a.inputs/'flags-1857.bin').read_bytes();assert hashlib.sha256(flags).hexdigest()==FLAGS_HASH
    kb=(a.inputs/'classes-1857.bin').read_bytes();assert hashlib.sha256(kb).hexdigest()==GROUP_HASH
    K=memoryview(kb).cast('I');gb=a.geometry45.read_bytes()
    assert hashlib.sha256(gb).hexdigest()=='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323'
    known=array('h');known.frombytes(gb[:2*N])
    pts=None
    if a.generate:pts=[[x for x,b in enumerate(flags[f*N:(f+1)*N]) if b==1] for f in range(F)]
    certificates=[] if a.generate else json.loads(a.certificate.read_bytes())
    output=[solve(t,a,flags,K,pts,None if a.generate else certificates[i],known) for i,t in enumerate((776,1745))]
    if a.generate:a.certificate.write_text(json.dumps(output,separators=(",",":"))+"\n")
    print([(c['case'],len(c['edges']),sum(len(e['events']) for e in c['edges'])) for c in output])

if __name__=='__main__':main()
