"""For the 574 branch, glue two of the known repeated-405 size-484 parents on a 405-edge core.
At most one 485 deletion can occur; 486 has already been excluded. Other
vertices have degree at least 89, with at most one of degree exactly 89.
This complete computation covers only the named parent and core subclass.
"""
import argparse,collections,gzip,hashlib,itertools,json,time
from functools import lru_cache
from pathlib import Path
from marked19 import make_graph,pack,positions,relabel,tuples
import pynauty
N=17
PAIRS=tuples(N,2)
PAIR_POS=positions(N,2)
TRIPLES=tuples(N,3)
ALL=(1<<N)-1
def setbits(b):
    while b:
        w=b&-b;yield w.bit_length()-1;b^=w
def as_edges(mask,rows):
    return [rows[i] for i in setbits(mask)]
def orbits_for_links(key,distinct,need_maps):
    edges=as_edges(key,TRIPLES)
    g=make_graph(N,edges)
    gens=[]
    for gen in pynauty.autgrp(g)[0]:
        p=tuple(gen[:N])
        assert sorted(p)==list(range(N))
        assert pack(N,3,([p[v] for v in t] for t in edges))==key
        lut=tuple(1<<PAIR_POS[tuple(sorted((p[a],p[b])))] for a,b in PAIRS)
        gens.append((p,lut))
    done=set()
    expected=set(distinct);orbits=[]
    ident=tuple(range(N))
    for source in sorted(expected):
        if source in done:continue
        transforms={source:ident};seen=[source]
        for mask in seen:
            for perm,lut in gens:
                image=sum(lut[i] for i in setbits(mask))
                if image not in transforms:
                    transforms[image]=tuple(perm[v] for v in transforms[mask]) if need_maps else ident
                    seen.append(image)
        done.update(seen)
        orbits.append((source,transforms))
    assert expected<=done
    return orbits
def pair_degrees(mask):
    adj=[0]*N
    for j in setbits(mask):
        a,b=PAIRS[j];adj[a]|=1<<b;adj[b]|=1<<a
    return adj,[a.bit_count() for a in adj]
def independent(adj,included,allowed,need):
    if need==0:
        yield included
    elif need>0:
        while allowed.bit_count()>=need:
            b=allowed&-allowed;allowed^=b;i=b.bit_length()-1
            yield from independent(adj,included|b,allowed&~adj[i],need-1)
def glue_for_core(key,records,profile=False):
    edges=as_edges(key,TRIPLES)
    deg=[sum(v in t for t in edges) for v in range(N)]
    marks={}
    for rec in records:
        link=int(rec[3],16);marks.setdefault(link,(rec[1],rec[2]))
    orbits=orbits_for_links(key,marks,not profile)
    nmaps=sum(len(s) for _,s in orbits)
    if profile:
        yield ("profile",[len(records),len(marks),len(orbits),nmaps,
               sum(sum(len(s) for _,s in orbits[z:]) for z in range(len(orbits)))])
        return
    k=key.bit_count()-394
    ar={}
    def adjacency(link):
        if link not in ar:ar[link]=pair_degrees(link)
        return ar[link]
    for oi,(P,_) in enumerate(orbits):
        ap,dp=adjacency(P)
        for Qsrc,images in orbits[oi:]:
            for Q,perm in images.items():
                aq,dq=adjacency(Q)
                partial=[h+a+b for h,a,b in zip(deg,dp,dq)]
                if min(partial)<88 or sum(x<=88 for x in partial)>1 or sum(x<=89 for x in partial)>k+1:continue
                forced=sum(1<<v for v,z in enumerate(partial) if z==88)
                if forced.bit_count()>k:continue
                adj=[p&q for p,q in zip(ap,aq)]
                if any((adj[v]&forced) for v in setbits(forced)):continue
                blocked=forced
                for v in setbits(forced):blocked|=adj[v]
                for C in independent(adj,forced,ALL^blocked,k-forced.bit_count()):
                    if sum(d+((C>>v)&1)==89 for v,d in enumerate(partial))>1:continue
                    e=edges+[(*PAIRS[j],N) for j in setbits(P)]+[(*PAIRS[j],N+1) for j in setbits(Q)]
                    e.extend((v,N,N+1) for v in setbits(C))
                    assert len(e)==574
                    canonical,rename=relabel(19,e)
                    yield ("positive",[format(canonical,"x"),format(key,"x"),*marks[P],*marks[Qsrc],perm,C,rename])
def read_fibres(file):
    groups=collections.defaultdict(list)
    with gzip.open(file,'rt') as f:
        for line in f:
            rec=json.loads(line)
            groups[int(rec[0],16)].append(rec)
    return groups
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--marked",type=Path,default=Path("known484-on405.jsonl.gz"))
    p.add_argument("--first",type=int,default=0);p.add_argument("--past-last",type=int)
    p.add_argument("--shard",type=int,default=0);p.add_argument("--shards",type=int,default=1)
    p.add_argument("--profile",action="store_true");p.add_argument("--out",type=Path,required=True)
    opt=p.parse_args();groups=read_fibres(opt.marked);keys=sorted(groups)
    sel=[i for i in range(opt.first,min(len(keys),opt.past_last or len(keys))) if i%opt.shards==opt.shard]
    count=0;rawpositives=0;unique=set();start=time.monotonic()
    with opt.out.open("wb") as dest,gzip.GzipFile(fileobj=dest,mode="wb",mtime=0) as out:
        for z,i in enumerate(sel):
            key=keys[i];positives=0
            for typ,rec in glue_for_core(key,groups[key],opt.profile):
                if typ=="positive":
                    rawpositives+=1;positives+=1
                    if rec[0] in unique:continue
                    unique.add(rec[0])
                out.write((json.dumps([i,typ,rec],separators=(",",":"))+"\n").encode())
            out.write((json.dumps([i,"done",{"core":format(key,"x"),"checked_markings":len(groups[key]),"positive_gluings":positives}],separators=(",",":"))+"\n").encode())
            count+=1
            if z%250==0:
                out.flush()
                print(json.dumps({"fibres_total":len(keys),"fibres_checked":count,"through":i,"raw_gluings":rawpositives,"unique":len(unique),"seconds":round(time.monotonic()-start,2)}),flush=True)
    print(json.dumps({"fibres_total":len(keys),"fibres_checked":count,"raw_gluings":rawpositives,
            "unique":len(unique),"output_sha256":hashlib.sha256(opt.out.read_bytes()).hexdigest()}),flush=True)
