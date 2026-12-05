"""Exact whole-pole enumeration and primitive neutral-row reduction.
Every neutral arc set partitions into inclusion-minimal neutral subsets. Splitting a compatible row preserves slot disjointness and acyclicity. No negative theorem is claimed for a truncated or budget-limited search."""
import argparse, collections, fractions, itertools, json, math, pathlib, subprocess, time
import run as native
import mixed_odd
phys=native.phys
from tile_cap_search import compatible_with_chains
def choices(groups):
    if not groups:
        yield 0,0
        return
    for w,e in groups[0]:
        for t,es in choices(groups[1:]):
            yield w+t, e|es

def masks_to_rows(masks,es):
    for m in masks:
        yield tuple(e for i,e in enumerate(es) if m>>i&1)

def primitive_masks(masks,n):
    # An accepted mask is inclusion-minimal. For any new mask, intersect
    # the primitive index with complements of missing-edge incidence sets.
    incidence=[0]*n
    live=0
    kept=[]
    full=(1<<n)-1
    for m in sorted(set(masks),key=lambda x:(x.bit_count(),x)):
        candidate=live
        missing=full^m
        while missing and candidate:
            b=missing&-missing
            candidate &= ~incidence[b.bit_length()-1]
            missing ^= b
        if candidate:
            continue
        idx=1<<len(kept)
        kept.append(m)
        live|=idx
        for i in range(n):
            if m>>i&1:incidence[i]|=idx
    return kept

def prune_unique_max(es):
    # At most one signed arc of each absolute difference is legal at a pole.
    # A unique largest positive p-adic denominator valuation cannot occur in
    # any zero sum: multiply by the common denominator and reduce modulo p.
    ds={abs(b-a) for a,b in es}
    vals={}
    for d in ds:
        x=d;p=2;v={}
        while p*p<=x:
            while x%p==0:
                v[p]=v.get(p,0)+1;x//=p
            p+=1
        if x>1:v[x]=v.get(x,0)+1
        vals[d]=v
    while ds:
        drop=set()
        for p in {p for d in ds for p in vals[d]}:
            m=max(vals[d].get(p,0) for d in ds)
            top=[d for d in ds if vals[d].get(p,0)==m]
            if m>0 and len(top)==1:drop.add(top[0])
        if not drop:break
        ds-=drop
    return [e for e in es if abs(e[1]-e[0]) in ds]

def check_decompositions(masks,minimal,n):
    # Exact incidence-indexed subset lookup, instead of scanning all retained
    # primitive masks for every raw mask. Remainders must be enumerated masks.
    index=[0]*n
    minimal_set=set(minimal)
    full=(1<<n)-1
    for i,q in enumerate(minimal):
        left=q
        while left:
            b=left&-left
            index[b.bit_length()-1]|=1<<i
            left^=b
    allrows=(1<<len(minimal))-1
    for m in masks:
        left=m
        while left and left not in minimal_set:
            cand=allrows
            missing=full^left
            while missing and cand:
                b=missing&-missing
                cand &= ~index[b.bit_length()-1]
                missing^=b
            assert cand
            q=minimal[(cand&-cand).bit_length()-1]
            assert q and (q&left)==q
            left^=q
            assert not left or left in masks

def mitm(es,limit=150000,row_limit=250000):
    es=sorted(set(prune_unique_max(es)))
    if not es:return [],True,[1,1],0
    L=math.lcm(*(abs(b-a) for a,b in es))
    g=collections.defaultdict(list)
    for i,(a,b) in enumerate(es):g[abs(b-a)].append((L//(b-a),1<<i))
    groups=[[(0,0)]+sorted(g[k]) for k in sorted(g)]
    halves=[[],[]]; sizes=[1,1]
    for group in sorted(groups,key=len,reverse=True):
        i=min(range(2),key=lambda j:sizes[j]);halves[i].append(group);sizes[i]*=len(group)
    if max(sizes)>limit:return [],False,sizes,0
    lookup=collections.defaultdict(list)
    for w,e in choices(halves[0]):lookup[w].append(e)
    masks=set()
    complete=True
    for w,e in choices(halves[1]):
        for f in lookup.get(-w,()):
            if e|f:masks.add(e|f)
            if len(masks)>=row_limit:complete=False;break
        if not complete:break
    raw_count=len(masks)
    if complete:
        minimal=primitive_masks(masks,len(es))
        # Independent decomposition check: every enumerated neutral row is a
        # disjoint union of retained neutral rows. At complete poles the
        # greedy remainder remains a member of the exact neutral universe.
        check_decompositions(masks,minimal,len(es))
        masks=minimal
    return list(masks_to_rows(masks,es)),complete,sizes,raw_count
def control():
    # Independent signed rational Cartesian product on small one-/two-direction domains.
    for S in (30,31):
        es=[((S-d)//2,(S+d)//2) for d in range(1,14) if (S-d)%2==0]
        for rev in (False,True):
            arcs=es+[e[::-1] for e in es if rev or e[0]%3==0]
            g=collections.defaultdict(list)
            for a,b in arcs:g[abs(b-a)].append((a,b))
            want=set()
            for rr in itertools.product(*[[None]+v for v in g.values()]):
                row=tuple(sorted(e for e in rr if e is not None))
                if row and sum(fractions.Fraction(1,b-a) for a,b in row)==0:want.add(row)
            got,complete,_,count=mitm(arcs)
            minimal={r for r in want if not any(set(q)<set(r) for q in want)}
            assert complete and count==len(want) and set(got)==minimal and len(got)==len(minimal)
    # Independent exact rational validation of iterative pruning across
    # randomly generated signed denominator domains.
    import random
    rng=random.Random(316208)
    count=0;removed=0
    for _ in range(400):
        ds=rng.sample(range(1,32),rng.randrange(1,9))
        es=[(0,s*d) for d in ds for s in (-1,1) if rng.randrange(3)]
        g=collections.defaultdict(list)
        for a,b in es:g[abs(b-a)].append((a,b))
        kept=set(prune_unique_max(es));removed+=len(es)-len(kept)
        for rr in itertools.product(*[[None]+v for v in g.values()]):
            row=[e for e in rr if e is not None]
            if sum((fractions.Fraction(1,b-a) for a,b in row),fractions.Fraction())==0:
                assert set(row)<=kept
            count+=1
    assert (count,removed)==(67697,2199)
    return dict(small_pole_controls=4,random_domains=400,rational_assignments=count,removed_arcs=removed,seed=316208)
def run(args):
    start=time.monotonic();out=args.out;out.parent.mkdir(parents=True,exist_ok=True)
    info=dict(C=args.C,shift=args.s,sink=args.z,core_id=args.core,solver="complete-pole primitive integer MITM / rollback DLX",scope="inclusion-minimal neutral subsets at complete poles; truncated poles retain every enumerated compatible row and the baseline",formal_exclusion=False,full_problem_solved=False,exact_upper_verified=False,cap_full_replay=False,solver_incumbent=False,control=control(),source_sha256=phys.digest(__file__))
    comp,nc,starts,ends,outs,ins=phys.free_chains(args.C,args.s,args.z,args.core)
    tails,heads=sorted(outs),sorted(ins);n=len(tails);assert nc==n+5
    raw=[(a,b) for a in tails for b in heads if a!=b and comp[a]!=comp[b]]
    arcs,rounds=phys.propagate(raw)
    by=collections.defaultdict(list)
    for a,b in arcs:by[a+b].append((a,b))
    baseline=native.baseline.neutral_rows(arcs,comp,args.C)+mixed_odd.odd_rows(arcs,comp)
    rows={(S,tuple(sorted(r))) for S,r in baseline};base_count=len(rows);stats=[]
    for S,es in sorted(by.items()):
        found,complete,sizes,raw_count=mitm(sorted(es))
        accepted=set()
        for r in found:
            if compatible_with_chains(r,comp):accepted.add((S,r))
        prior={r for r in rows if r[0]==S}
        if complete:
            # Check every prior compatible row independently decomposes into
            # retained compatible primitives. A subset of a forest is a forest.
            for _,r in prior:
                remaining=set(r)
                while remaining:
                    q=next((q for _,q in accepted if set(q)<=remaining),None)
                    assert q
                    remaining.difference_update(q)
            rows.difference_update(prior)
        rows.update(accepted)
        stats.append(dict(S=S,arcs=len(es),pruned_arcs=len(es)-len(prune_unique_max(es)),half_sizes=sizes,enumeration_complete=complete,neutral_subsets=raw_count,retained_before_compatibility=len(found),compatible_rows=len(accepted),prior_rows=len(prior)))
        with out.with_suffix(".pole-progress.jsonl").open("a") as pf:
            pf.write(json.dumps(stats[-1])+"\n")
    rows=sorted(rows,key=lambda x:(len(x[1]),x[0],x[1]))
    for S,r in rows:
        assert all(a+b==S for a,b in r) and len({abs(b-a) for a,b in r})==len(r)
        assert len({a for a,b in r})==len(r)==len({b for a,b in r})
        assert sum(fractions.Fraction(1,b-a) for a,b in r)==0
        assert compatible_with_chains(r,comp)
    oc={a:i for i,a in enumerate(tails)};ic={b:n+i for i,b in enumerate(heads)}
    packet=out.with_suffix(".dlx")
    with packet.open("w") as f:
        print(2*n,nc,len(rows),file=f)
        for S,r in rows:print(2*len(r),len(r),*[oc[a] for a,b in r],*[ic[b] for a,b in r],*[c for a,b in r for c in (comp[a],comp[b])],file=f)
    cat=out.with_suffix(".rows.json");phys.write_json(cat,rows)
    info.update(raw_arcs=len(raw),supported_arcs=len(arcs),propagation_rounds=rounds,base_rows=base_count,rows=len(rows),rows_by_arity=dict(collections.Counter(len(r) for S,r in rows)),all_poles_complete=all(s["enumeration_complete"] for s in stats),pole_stats=stats,free_slots=n,columns=2*n,chain_components=nc,tail_labels=tails,head_labels=heads,tail_components=[comp[a] for a in tails],head_components=[comp[b] for b in heads],packet_sha256=phys.digest(packet),row_catalog_sha256=phys.digest(cat),build_seconds=time.monotonic()-start,binary_sha256=phys.digest(args.binary))
    phys.write_json(out.with_suffix(".model.json"),info)
    proc=subprocess.run([str(args.binary.resolve()),str(packet),"100","0","0"],capture_output=True,text=True,check=True,timeout=115)
    result=json.loads(proc.stdout);assert result["status"] in ("FOUND","BUDGET","EXHAUSTED")
    info.update(status=result["status"],search=result,solver_incumbent=result["status"]=="FOUND")
    if info["solver_incumbent"]:
        ids=result["row_ids"];assert len(set(ids))==len(ids) and all(0<=i<len(rows) for i in ids)
        selected=[e for i in ids for e in rows[i][1]]
        assert collections.Counter(a for a,b in selected)==collections.Counter(tails)
        assert collections.Counter(b for a,b in selected)==collections.Counter(heads)
        phys.save_incumbent(info,out,selected)
    info["total_seconds"]=time.monotonic()-start
    phys.write_json(out.with_suffix(".receipt.json"),info)
    print(json.dumps({k:info[k] for k in ("status","rows","base_rows","all_poles_complete","rows_by_arity","search","exact_upper_verified","cap_full_replay")}),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    for k in ("C","s","z","core"):p.add_argument(k,type=int)
    p.add_argument("--out",type=pathlib.Path,required=True);p.add_argument("--binary",type=pathlib.Path,required=True)
    run(p.parse_args())
