"""Search two-square prefix tilings from signed square templates and published oblong dissections."""
import argparse
import json
from collections import defaultdict
from pathlib import Path
from inputs import grouped_inputs, load_rules

def labels(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()
        mask ^= bit

def write_result(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,separators=(",",":"))+"\n")
    tmp.replace(path)

def alternatives(n, rules):
    out = {p:[1<<(p-1)] for p in range(1,n+1)}
    for p,m in rules:
        if m.bit_length()<=n:
            out.setdefault(p,[]).append(m)
    return out

def slot_domains(mask, opts, full):
    result=[]
    must=0
    may=0
    for p in labels(mask):
        choices=opts.get(p,())
        if not choices:
            return None
        common=full
        union=0
        for val in choices:
            common &= val
            union |= val
        if common & must:
            return None
        must |= common
        may |= union
        result.append((p,choices))
    return must,may,result

def cover(slots, available, budget):
    nodes=0
    picks=[]
    def visit(rows, rem):
        nonlocal nodes
        if not rows:
            return not rem
        nodes+=1
        if nodes>budget:
            raise TimeoutError
        forced=union=0
        best_j=-1
        best=None
        for j,(_,choices) in enumerate(rows):
            live=[x for x in choices if not x&~rem]
            if not live:
                return False
            common=rem
            for x in live:
                union |= x
                common &= x
            if common & forced:
                return False
            forced |= common
            if best is None or len(live)<len(best):
                best_j,best=j,live
        if rem & ~union:
            return False
        p=rows[best_j][0]
        tail=rows[:best_j]+rows[best_j+1:]
        for x in best:
            picks.append((p,x))
            if visit(tail,rem^x):
                return True
            picks.pop()
        return False
    try:
        found=visit(slots,available)
        return found,nodes,[(p,format(m,"x")) for p,m in picks] if found else []
    except TimeoutError:
        return None,nodes,[]

def solve_dimension(n,a,b,src,anchors,rules,mode,budget,out):
    full=(1<<n)-1
    opts=alternatives(n,rules)
    stat={"n":n,"sides":[a,b],"mode":mode,"sourcePairs":0,"forcedCompatible":0,
          "supportCompatible":0,"searches":0,"nodes":0,"capped":0,"wins":[]}
    for s,t in ([(a,b)] if a==b else [(a,b),(b,a)]):
        templates=[]
        for m,cert in src.get(s,[]):
            ds=slot_domains(m,opts,full)
            if ds is not None:
                templates.append((m,cert,*ds))
        if not templates:
            continue
        peer_rows=[]
        for m in anchors.get(t,()):
            if m.bit_length()>n:continue
            if mode=="fixed":
                peer_rows.append((m,m,m,()))
            else:
                ds=slot_domains(m,opts,full)
                if ds is not None:
                    peer_rows.append((m,*ds))
        if mode=="both":
            present={r[0] for r in peer_rows}
            for m,_ in src.get(t,[]):
                if m not in present:
                    ds=slot_domains(m,opts,full)
                    if ds is not None:
                        peer_rows.append((m,*ds))
        for m,cert,must,may,slots in templates:
            for peer,need,reach,ps in peer_rows:
                stat["sourcePairs"]+=1
                if must&need:continue
                stat["forcedCompatible"]+=1
                if (may|reach)!=full:continue
                stat["supportCompatible"]+=1
                first=[(("template",p),cs) for p,cs in slots]
                second=[(("peer",p),cs) for p,cs in ps]
                rem=full^peer if mode=="fixed" else full
                stat["searches"]+=1
                found,nodes,picks=cover(first+second,rem,budget)
                stat["nodes"]+=nodes
                if found is None:stat["capped"]+=1
                if found:
                    win={"n":n,"sides":[s,t],"mode":mode,"template":format(m,"x"),
                         "certificate":cert,"peer":format(peer,"x"),"choices":picks}
                    stat["wins"].append(win)
                    write_result(out/"full-inventory-witness.json",win)
                    return stat
    return stat

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("out",type=Path)
    parser.add_argument("--mode",choices=["fixed","both"],default="fixed")
    parser.add_argument("--budget",type=int,default=1000000)
    parser.add_argument("--first",type=int,default=2)
    parser.add_argument("--last",type=int,default=160)
    args=parser.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    dims,sources,anchors=grouped_inputs(out)
    rules,new=load_rules()
    assert len(rules)==190615 and len(new)==59680
    # Labels 1, 2 and 3 subdivide a 4-by-5 oblong. Check that exact cover
    # can choose that substitution together with the identity of label 5.
    found,_,picks=cover([(4,[8,7]),(5,[16])],23,100)
    assert found and dict(picks)=={4:"7",5:"10"}
    assert cover([(4,[8,7]),(5,[16])],27,100)[0] is False
    source=defaultdict(list)
    for hexmask,s,*cert in sources:
        source[s].append((int(hexmask,16),cert))
    results=[]
    for n,a,b in dims:
        if not args.first<=n<=args.last:continue
        r=solve_dimension(n,a,b,source,anchors,rules,args.mode,args.budget,out)
        results.append(r)
        write_result(out/("results-"+args.mode+".json"),results)
        print(json.dumps({k:v for k,v in r.items() if k!="wins"}),flush=True)
        if r["wins"]:break
if __name__ == "__main__":
    main()
