"""Check each independent tail lemma, preserve exact objects, and compare every generated DIMACS clause."""
import hashlib,json,os,pathlib,shutil,subprocess,sys,time
from itertools import combinations
from pathlib import Path
a=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
modules=[
 ("PrefixSemantics","lower204/sat",[]),
 ("TypedClauses","lower204/sat",["PrefixSemantics"]),
 ("Formula204","lower204/sat",["TypedClauses"]),
 ("Window204","lower204/sat",["Formula204"]),
 ("Tight139","lower138",["PrefixSemantics"]),
 ("Qualified139","lower138",["Tight139"]),
 ("HalfDisjunction","lower138",["Qualified139"]),
 ("BorderClauses139","lower138",["HalfDisjunction"]),
 ("Typed138","lower138/propositional",["PrefixSemantics"]),
 ("Changes138","lower138/propositional",["Typed138"]),
 ("IntervalCounts","lower138/propositional",["Typed138"]),
 ("PureOriginal138","lower138/propositional",["IntervalCounts"]),
 ("Sharp138","lower138",["PrefixSemantics"]),
 ("Tail139","lower138",["HalfDisjunction","IntervalCounts"]),
 ("TailOrder139","lower138",["Tail139"]),
 ("TailRows139","lower138",["TailOrder139","BorderClauses139"]),
 ("H4Boundary139","lower138",["HalfDisjunction","Window204"]),
 ("TailCanonical139","lower138",["H4Boundary139","TailRows139"]),
]
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
states={};records=[]
for name,subdir,needs in modules:
    if any(not states[n] for n in needs):states[name]=False;records.append({"module":name,"skipped_requirements":needs});continue
    lean=Path(name+".lean");obj=Path(name+".olean");shutil.copyfile(a/subdir/lean.name,lean)
    log=out/(name+".log");tim=out/(name+".time");cmd=["lean","-j1","-DElab.async=false","-o",str(obj),str(lean)]
    t=time.monotonic()
    with log.open("w") as f:ret=subprocess.run(["/usr/bin/time","-f","%M","-o",str(tim),*cmd],stdout=f,stderr=subprocess.STDOUT)
    txt=log.read_text();print(name,ret.returncode,txt,flush=True)
    states[name]=ret.returncode==0 and "warning:" not in txt and "error:" not in txt
    item={"module":name,"returncode":ret.returncode,"warning_free":states[name],"elapsed":round(time.monotonic()-t,3),"command":cmd,"peak_kib":int(tim.read_text().strip().splitlines()[-1]),"source":h(lean)}
    shutil.copyfile(lean,out/lean.name)
    if ret.returncode==0:item["object"]=h(obj);shutil.copyfile(obj,out/obj.name)
    records.append(item)
if states["TailRows139"]:
    shutil.copyfile(a/"lower138/EmitTail139.lean","EmitTail139.lean")
    with (out/"cardinality-21-tail-conditions.cnf").open("w") as f:
        ret=subprocess.run(["lean","--run","EmitTail139.lean"],stdout=f,stderr=subprocess.PIPE,text=True)
    if ret.returncode:print(ret.stderr,flush=True);states["emit"]=False
    else:
        f=out/"cardinality-21-tail-conditions.cnf";lines=[s for s in f.read_text().splitlines() if not s.startswith("c ")]
        assert lines.pop(0)=="p cnf 278 3600"
        actual=[tuple(map(int,row.split())) for row in lines]
        L=[b+i for b in (0,17,34,102,119,136) for i in range(3)]
        pairs={(-(u+1),-(139+v+1),0) for u in L for v in L}
        single={(-(u+1),-(261+i+1),-(261+j+1),0) for u in L for i,j in combinations(range(14),2)}
        ordered={(-(u+1),-(244+i+1),-(261+j+1),0) for u in L for i,j in combinations(range(14),2)}
        assert len(actual)==len(set(actual))==3600 and set(actual)==pairs|single|ordered
        states["emit"]=True;records.append({"file":f.name,"sha256":h(f),"bytes":f.stat().st_size,"original_278_variables":True,"required_cardinality_cap":21,"pair_rows":len(pairs),"singleton_tail_rows":len(single),"ordered_tail_rows":len(ordered)})
(out/"module-checks.json").write_text(json.dumps(records,indent=2)+"\n")
assert all(states.values()),[k for k,v in states.items() if not v]
