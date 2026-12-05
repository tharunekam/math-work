"""Independent full gluing check with BLISS, oriented bare links and all k-subsets.
Neither the original nauty implementation nor its core classes are imported.
"""
import argparse,collections,functools,gzip,hashlib,itertools,json,time
from pathlib import Path
import igraph
@functools.lru_cache(None)
def positions(n,k):
    edges=tuple(itertools.combinations(range(n),k))
    return edges,{t:i for i,t in enumerate(edges)}
def bits(x):
    while x:
        y=x&-x;yield y.bit_length()-1;x-=y
def graph(n,rows):
    return igraph.Graph(n+len(rows),[(v,n+j) for j,e in enumerate(rows) for v in e],directed=False)
def encode(n,k,edges,p):
    _,ix=positions(n,k)
    return sum(1<<ix[tuple(sorted(p[v] for v in edge))] for edge in edges)
def canon(n,rows):
    g=graph(n,rows)
    p=g.canonical_permutation(color=[0]*n+[1]*len(rows))
    # Restrict the canonical numbering to the original-vertex color.
    new_to_old=[v for v in p if v<n]
    m=[0]*n
    for new,old in enumerate(new_to_old):m[old]=new
    assert sorted(m)==list(range(n))
    return encode(n,3,rows,m),m
def check(n,base,target,parents,expected,source):
    start=time.monotonic();old=n-2;minimum=target-base;k0=2*base-target
    oe,oi=positions(old,3);ps,pi=positions(old,2);se,_=positions(old+1,3)
    cores=collections.defaultdict(set);markings=0
    for i,parent in enumerate(parents):
        edges=[se[j] for j in bits(parent)]
        assert len(edges)==base
        for u in range(old+1):
            def fix(T):return tuple(v-(v>u) for v in T if v!=u)
            core=[fix(t) for t in edges if u not in t]
            if not k0<=len(core)<=k0+old:continue
            key,lab=canon(old,core)
            lk=encode(old,2,[fix(t) for t in edges if u in t],lab)
            cores[key].add(lk);markings+=1
        if i%400==0:print(json.dumps({"n":n,"marked_through":i,"elapsed":round(time.monotonic()-start,2)}),flush=True)
    print(json.dumps({"n":n,"marked":markings,"cores":len(cores),"parent_source":source}),flush=True)
    wanted={}
    if expected is not None:
        te,_=positions(n,3)
        for z,m in enumerate(expected):
            w,_=canon(n,[te[j] for j in bits(m)])
            assert w not in wanted
            wanted[w]=z
    allmask=(1<<old)-1
    stars=[sum(1<<j for j,p in enumerate(ps) if v in p) for v in range(old)]
    pair_matrix=[0]*(1<<old)
    for S in range(1,1<<old):
        b=S&-S;v=b.bit_length()-1;others=S^b
        pair_matrix[S]=pair_matrix[others]|sum(1<<pi[tuple(sorted((v,w)))] for w in bits(others))
    total_pq=0;admitted=0;constructed=0;seen=set();nons=0
    for ki,(key,links) in enumerate(cores.items()):
        rows=[oe[i] for i in bits(key)]
        g=graph(old,rows)
        gens=[p[:old] for p in g.automorphism_group(color=[0]*old+[1]*len(rows))]
        transforms=[]
        for p in gens:
            assert sorted(p)==list(range(old)) and encode(old,3,rows,p)==key
            transforms.append(tuple(1<<pi[tuple(sorted((p[v],p[w])))] for v,w in ps))
        # Expand every marked link into a full pool of labelled images. The
        # first link can be fixed to each source mark by applying a common relabelling.
        qset=set(links);qpool=list(qset)
        for q in qpool:
            for tr in transforms:
                image=sum(tr[j] for j in bits(q))
                if image not in qset:qpool.append(image);qset.add(image)
        qdeg={q:[(q&s).bit_count() for s in stars] for q in qpool}
        dk=[sum(v in e for e in rows) for v in range(old)]
        k=key.bit_count()-k0
        for p in links:
            for q in qpool:
                total_pq+=1
                ds=[x+y+z for x,y,z in zip(dk,qdeg[p],qdeg[q])]
                if min(ds)<minimum-1:continue
                req=sum(1<<v for v,val in enumerate(ds) if val==minimum-1)
                count=k-req.bit_count()
                if count<0:continue
                overlap=p&q
                if pair_matrix[req]&overlap:continue
                admitted+=1
                allowed=[v for v in range(old) if not(req>>v&1) and not(pair_matrix[req|(1<<v)]&overlap)]
                for fill in itertools.combinations(allowed,count):
                    sel=req|sum(1<<v for v in fill)
                    if pair_matrix[sel]&overlap:continue
                    e=rows+[(a,b,old) for j,(a,b) in enumerate(ps) if p>>j&1]
                    e+=[(a,b,old+1) for j,(a,b) in enumerate(ps) if q>>j&1]
                    e+=[(v,old,old+1) for v in bits(sel)]
                    assert len(e)==target
                    rep,_=canon(n,e);constructed+=1;seen.add(rep)
                    if expected is not None and rep not in wanted:
                        nons+=1;print(json.dumps({"unexpected_positive":format(rep,"x")}),flush=True)
        if ki%1000==0:print(json.dumps({"n":n,"cores_through":ki,"considered_pairs":total_pq,"positives":constructed,"distinct":len(seen),"elapsed":round(time.monotonic()-start,2)}),flush=True)
    if expected is not None:
        assert not nons and seen==set(wanted)
    return {"schema":"w67-order19-independent-bliss-replay-v1","igraph":igraph.__version__,"n":n,"M":target,"m":base,
        "parents":len(parents),"marked":markings,"cores":len(cores),"ordered_pair_placements":total_pq,
        "pair_placements_after_degree_cuts":admitted,"labelled_positive_visits":constructed,
        "isomorphism_classes":len(seen),"matched_every_expected_class":expected is not None and seen==set(wanted),
        "source_hash":source,"elapsed_seconds":round(time.monotonic()-start,2)}
if __name__=="__main__":
 import random
 rng=random.Random(2028059)
 for n in (5,8,12,16):
    triples=list(itertools.combinations(range(n),3))
    ed=rng.sample(triples,len(triples)*3//5);before=canon(n,ed)[0]
    for _ in range(4):
        perm=rng.sample(range(n),n);renamed=[tuple(perm[v] for v in t) for t in ed]
        assert canon(n,renamed)[0]==before
 p=argparse.ArgumentParser();p.add_argument("--n",choices=[18,19],type=int,required=True)
 p.add_argument("--roster",type=Path,default=Path("order18-485.json"));p.add_argument("--out",type=Path,required=True)
 opt=p.parse_args();data=opt.roster.read_bytes();found=[int(x,16) for x in json.loads(data)]
 assert hashlib.sha256(data).hexdigest()=="3962bf1c12e0f72da6ef57a2b0ce38a11c41bb36515849aa1b523dc21081d25d"
 if opt.n==18:
    old=Path("published17masks.txt").read_bytes()
    sha=hashlib.sha256(old).hexdigest()
    assert sha=="935c22a6eead9f9cca6005f0f07776b749cda76624d94378fb517b03faf745d8"
    parents=[int(x) for x in old.splitlines()]
    result=check(18,405,485,parents,found,sha)
 else:
    # Empty list is the expected result for the 575-edge contradiction. A
    # positive witness is printed and forces failure instead of being lost.
    result=check(19,485,575,found,[],hashlib.sha256(data).hexdigest())
 opt.out.write_text(json.dumps(result,indent=2)+"\n");print(json.dumps(result),flush=True)
