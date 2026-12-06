"""Independently check a positive LRAT, then find source reasons for marked guards."""
import argparse
from array import array
import hashlib
import json
from pathlib import Path


def bits(row):
    p=n=0
    for x in row:
        if x>0:p|=1<<(x-1)
        else:n|=1<<(-x-1)
    return p,n
def strict(db,clause,hints):
    false,true=bits(clause)
    if true&false:raise ValueError("tautological target")
    for number,h in enumerate(hints):
        p,n=db[h]
        if p&true or n&false:raise ValueError(("satisfied hint",h))
        a=p & ~false
        b=n & ~true
        if not (a|b):
            if number+1!=len(hints):raise ValueError("early conflict")
            return
        if (a and b) or (a|b).bit_count()!=1:raise ValueError(("non-unit",h))
        if a:true|=a
        else:false|=b
    raise ValueError("missing final conflict")
def decode(p,n):
    while p:
        b=p&-p;yield b.bit_length();p-=b
    while n:
        b=n&-n;yield -b.bit_length();n-=b
def reason(db,seed):
    true,false=bits(seed)
    initial=(true,false)
    if true&false:raise ValueError("bad guard")
    log=[];via={}
    while True:
        old=(true,false)
        for j in range(1,len(db)):
            p,n=db[j]
            if p&true or n&false:continue
            a=p&~false;b=n&~true
            if not(a|b):
                needed=p|n;seq=[]
                for lit in reversed(log):
                    bit=1<<(abs(lit)-1)
                    if needed&bit:
                        h=via[lit];seq.append(h)
                        r,s=db[h]
                        needed|=(r|s)&~bit
                seq.reverse();seq.append(j)
                target=[-x for x in seed if needed&(1<<(abs(x)-1))]
                strict(db,target,seq)
                return target,seq
            if a and b or (a|b).bit_count()!=1:continue
            if a:lit=a.bit_length();true|=a
            else:lit=-b.bit_length();false|=b
            via[lit]=j;log.append(lit)
        if old==(true,false):return None

def main(source,proof,catalog,roster,events,out):
    data=source.read_bytes()
    if hashlib.sha256(data).hexdigest()!="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729":
        raise ValueError("incorrect original input")
    db=[(0,0)]+[bits(tuple(map(int,l.split()[:-1]))) for l in data.splitlines()[1:]]
    initial=len(db)-1
    reasons=[None]*len(db);hint_count=0
    with proof.open() as tape,catalog.open() as supplied:
        for line in tape:
            w=list(map(int,line.split()));i=w.index(0);a=w[1:i];hs=w[i+1:-1]
            if w[0]!=len(db) or w[-1] or any(h<=0 or h>=len(db) for h in hs):raise ValueError("bad positive encoding")
            if supplied.readline().split()!=[str(x) for x in a]+['0']:raise ValueError("different learned row")
            strict(db,a,hs);db.append(bits(a));reasons.append(array('i',hs));hint_count+=len(hs)
        if supplied.readline():raise ValueError("surplus catalog row")
    print("validated",len(db)-1-initial,hint_count,flush=True)
    guards=json.loads(roster.read_bytes())
    targets=list(events.read_text().splitlines())
    finals=[]
    for row in targets:
        w=row.split();i=int(w[0]);guard=guards[i]
        if w[1]=="forces":guard=guard+[-int(w[2])]
        elif w[1]!="excluded":raise ValueError("unexpected event")
        check=reason(db,guard)
        if check is None:raise ValueError("could not reproduce target")
        clause,hints=check;finals.append((row,clause,hints))
    used=set()
    todo=[h for _,_,hs in finals for h in hs if h>initial]
    while todo:
        i=todo.pop()
        if i not in used:
            used.add(i);todo.extend(h for h in reasons[i] if h>initial)
    remap=lambda h: h if h<=initial else numbers[h]
    numbers={n:initial+k+1 for k,n in enumerate(sorted(used))}
    keep=db[:initial+1].copy()
    record=[]
    with (out/"effects-original.lrat").open("w") as f:
        def add(row,hs):
            trimmed=[remap(h) for h in hs]
            strict(keep,row,trimmed);label=len(keep);keep.append(bits(row))
            f.write(" ".join(map(str,[label,*row,0,*trimmed,0]))+"\n")
            return label
        for h in sorted(used):add(list(decode(*db[h])),reasons[h])
        for e,c,hs in finals:record.append(dict(event=e,clause=c,trimmed_line=add(c,hs)))
    result=dict(complete_independent_additions=len(db)-initial-1,complete_positive_hints=hint_count,
                strictly_source_bound_targets=record,needed_intermediates=len(used),
                standalone_effects_sha256=hashlib.sha256((out/"effects-original.lrat").read_bytes()).hexdigest())
    (out/"independent.json").write_text(json.dumps(result,indent=2)+"\n")
    print("needed ",len(used)," effects ",len(finals),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    for name in ("source","proof","catalog","guard","events","out"):p.add_argument(name,type=Path)
    a=p.parse_args();main(a.source,a.proof,a.catalog,a.guard,a.events,a.out)
