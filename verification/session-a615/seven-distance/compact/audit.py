"""Independent, untrusted replay of all concrete packed twin traces.

This tests the actual numerical expression in the final Lean source using
direct graph distances. The authoritative proof remains Tree.reject and
the Lean kernel evaluation of each trace.
Session sess-20261210-0059-a615.
"""
from pathlib import Path
import re
import json
import hashlib
import sys
sys.path.append(str(Path(__file__).resolve().parent.parent/'replay'))
from packed import decode


def vertices(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b


def insert(g,s,x,y):
    u=tuple(list(r) for r in g)
    u[s][x]|=1<<y
    u[1-s][y]|=1<<x
    return u


def within(g,s,x,d):
    side=s
    seen=[0,0]
    new=1<<x
    seen[s]=new
    for _ in range(d):
        nxt=0
        for i in vertices(new):
            nxt|=g[side][i]
        side=1-side
        new=nxt&~seen[side]
        seen[side]|=new
    return seen[side]


def upper(g,b,s,x):
    original=g[s][x]
    if original.bit_count()>=3:
        return original
    room=sum(1<<i for i,row in enumerate(g[1-s]) if row.bit_count()<3)
    return original|(room&~(within(g,s,x,7)|b[s][x]))


def certify(g,tree,stats):
    empty=tuple([0]*35 for _ in range(2))

    def rec(g,b,t):
        k,v,*rest=t
        stats[k]+=1
        if k==3:
            m=rest[0]
            assert m.bit_count()==5
            assert all(within(g,v,x,4)&m==1<<x for x in vertices(m))
            assert all(row.bit_count()==3 for r in g for row in r)
            return
        if k in (1,4):
            v,y=divmod(v,35)
            s,x=divmod(v,35)
            added=insert(g,s,x,y)
            if k==1:
                u=upper(g,b,s,x)
                assert u.bit_count()==3 and (u>>y)&1
                rec(added,empty,rest[0])
            else:
                assert upper(added,b,s,x).bit_count()<3
                rec(g,insert(b,s,x,y),rest[0])
            return
        s,x=divmod(v,35)
        upper_row=upper(g,b,s,x)
        if k==0:
            assert upper_row.bit_count()<3
            return
        assert k==2 and g[s][x].bit_count()<3
        left=upper_row&~g[s][x]
        for y,z,child in rest[0]:
            assert g[1-s][y]==g[1-s][z]
            assert left&(1<<y)
            rec(insert(g,s,x,y),empty,child)
            left&=~((1<<y)|(1<<z))
        assert not left

    rec(g,empty,tree)


def audit(folder):
    starts=(folder.parent/"replay/TwinStarts.lean").read_text()
    tables=[tuple(int(h,16) for h in p) for p in re.findall(r"\((0x[a-f0-9]+),(0x[a-f0-9]+)\)",starts)]
    src=(folder/"TwinReplay.lean").read_text()
    parts=re.findall(r"attach \(ns := \[([^\]]+)\]\)",src)
    trees=[int(n.strip(),16) for section in reversed(parts) for n in section.split(",")]
    assert len(trees)==len(tables)==174
    summary=[0]*5
    for pair,n in zip(tables,trees):
        graph=tuple([(h>>(35*x))%2**35 for x in range(35)] for h in pair)
        certify(graph,decode(64,n),summary)
    print(json.dumps({"starts":len(trees),"dead":summary[0],"forced":summary[1],
        "branch":summary[2],"five":summary[3],"excluded":summary[4],
        "source_sha256":hashlib.sha256(src.encode()).hexdigest(),
        "start_sha256":hashlib.sha256(starts.encode()).hexdigest()}))


if __name__=="__main__":
    audit(Path(__file__).resolve().parent)
