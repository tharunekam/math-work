"""Exact integer whole-pole meet-in-the-middle candidate catalogue.
Truncated poles retain all compatible 3/4 rows; no negative theorem is claimed."""
import argparse, collections, fractions, itertools, json, math, pathlib, subprocess, time
import run as native
import mixed_odd
phys=native.phys
from tile_cap_search import compatible_with_chains
def choices(groups):
    if not groups:
        yield 0,()
        return
    for w,e in groups[0]:
        for t,es in choices(groups[1:]):
            yield w+t, es+(() if e is None else (e,))
def mitm(es,limit=120000,row_limit=4000):
    L=math.lcm(*(abs(b-a) for a,b in es))
    g=collections.defaultdict(list)
    for a,b in es:g[abs(b-a)].append((L//(b-a),(a,b)))
    groups=[[(0,None)]+sorted(g[k]) for k in sorted(g)]
    halves=[[],[]]; sizes=[1,1]
    for group in sorted(groups,key=len,reverse=True):
        i=min(range(2),key=lambda j:sizes[j]);halves[i].append(group);sizes[i]*=len(group)
    if max(sizes)>limit:return [],False,sizes
    lookup=collections.defaultdict(list)
    for w,e in choices(halves[0]):lookup[w].append(e)
    rows=[]
    for w,e in choices(halves[1]):
        for f in lookup.get(-w,()):
            if e or f:
                rows.append(tuple(sorted(e+f)))
                if len(rows)>=row_limit:return rows,False,sizes
    return rows,True,sizes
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
            got,complete,_=mitm(arcs)
            assert complete and set(got)==want and len(got)==len(want)
    return "four exact rational Cartesian-product controls passed"
def run(args):
    start=time.monotonic();out=args.out;out.parent.mkdir(parents=True,exist_ok=True)
    info=dict(C=args.C,shift=args.s,sink=args.z,core_id=args.core,solver="whole-pole integer MITM / rollback DLX",scope="whole neutral subsets at complete poles; truncated poles use discovered rows and all compatible triples/quartets",formal_exclusion=False,full_problem_solved=False,exact_upper_verified=False,cap_full_replay=False,solver_incumbent=False,control=control(),source_sha256=phys.digest(__file__))
    comp,nc,starts,ends,outs,ins=phys.free_chains(args.C,args.s,args.z,args.core)
    tails,heads=sorted(outs),sorted(ins);n=len(tails);assert nc==n+5
    raw=[(a,b) for a in tails for b in heads if a!=b and comp[a]!=comp[b]]
    arcs,rounds=phys.propagate(raw)
    by=collections.defaultdict(list)
    for a,b in arcs:by[a+b].append((a,b))
    baseline=native.baseline.neutral_rows(arcs,comp,args.C)+mixed_odd.odd_rows(arcs,comp)
    rows={(S,tuple(sorted(r))) for S,r in baseline};base_count=len(rows);stats=[]
    for S,es in sorted(by.items()):
        found,complete,sizes=mitm(sorted(es))
        accepted=set()
        for r in found:
            if compatible_with_chains(r,comp):accepted.add((S,r))
        prior={r for r in rows if r[0]==S}
        if complete:assert prior<=accepted
        rows.update(accepted)
        stats.append(dict(S=S,arcs=len(es),half_sizes=sizes,enumeration_complete=complete,neutral_subsets=len(found),compatible_rows=len(accepted),prior_rows=len(prior)))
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
    proc=subprocess.run([str(args.binary.resolve()),str(packet),"45","0","0"],capture_output=True,text=True,check=True,timeout=55)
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
