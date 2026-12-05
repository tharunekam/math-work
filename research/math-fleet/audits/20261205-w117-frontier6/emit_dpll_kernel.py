"""Build a kernel proof of an original frontier child from binary resolution and unit branches."""
import argparse, gzip, hashlib, io, json, os, pathlib, sys, tarfile
from pathlib import Path

def sha(b):return hashlib.sha256(b).hexdigest()
def lit(v):return f"({abs(v)-1}, {'true' if v>0 else 'false'})"
def lean_list(xs):return "["+", ".join(xs)+"]"
def guard(branch):return "under "+lean_list(lit(x) for x in reversed(branch))

def origins():
    out=[]
    for name,m,sign in [("red",2,-1),("blue",16,1)]:
        for d in range(1,277//m+1):
            for a in range(278-m*d):
                out.append((f".{name} {d-1} {a}",[sign*(a+t*d+1) for t in range(m+1)]))
    out.extend((f".pair {d-1}",[-(279-2*d),-(279-d)]) for d in range(1,140))
    out.extend([(".end277",[-278]),(".end276",[-277]),(".witness",list(range(262,277)))])
    return out

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--residual",type=Path,required=True)
    parser.add_argument("--audit",type=Path,required=True)
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args();args.out.mkdir(exist_ok=True,parents=True)
    sys.path.insert(0,str(args.residual))
    from residual_rup import read_inputs,replay
    orig,_,_=read_inputs(args.residual/"inputs")
    source=(args.audit/"direct-rTTTTT-original.json").read_bytes()
    ticket=json.loads(source); assert ticket["frontier"]==6 and ticket["path"]=="rTTTTT"
    original=(args.residual/"frontier/signed-separation.json").read_bytes()
    assert sha(original)==ticket["frontier_sha256"]
    parent=json.loads(original)["frontier"][6]["cube"]
    projection=json.loads((args.audit/"projections.json").read_bytes())
    split=next(k["split"] for k in projection["projections"] if k["path"]=="rTTTTT")
    cube=ticket["cube"];assert cube==split+parent
    steps=ticket["steps"];replay(orig,cube,steps)
    data=origins();assert [c for _,c in data]==[list(c) for c in orig]
    data.extend((f".guard {lit(x)}",[x]) for x in cube)
    boundary=len(data)
    roots=[];nodes={};row_sizes=[]
    for ix,(clause,hints) in enumerate(steps,start=boundary+1):
        choice=[-v for v in clause]
        if max(hints)<=boundary:
            # Recover only the original branch-assumption units actually used by this conflict.
            assumed=set(choice);current=set(choice);essential=[]
            for n,h in enumerate(hints):
                c=data[h-1][1]
                assert not any(x in current for x in c)
                for x in c:
                    if -x in assumed and -x not in essential:essential.append(-x)
                free=[x for x in c if -x not in current]
                if free:
                    assert len(free)==1 and n<len(hints)-1;current.add(free[0])
                else:assert n==len(hints)-1
            rows=[(f".guard {lit(x)}",[x]) for x in essential]+[data[h-1] for h in hints]
            # Reordered local input rows are numbered exactly in propagation order.
            replay([tuple(c) for _,c in rows],[],[[[],list(range(1,len(rows)+1))]])
            nodes[ix]=(choice,[a for a,_ in rows],None);row_sizes.append(len(rows))
        else:
            assert len(hints)==2 and all(boundary<h<ix for h in hints)
            left,right=hints;lc,rc=nodes[left][0],nodes[right][0]
            assert lc[:-1]==rc[:-1]==choice and lc[-1]==-rc[-1]
            yes,no=(left,right) if lc[-1]>0 else (right,left)
            nodes[ix]=(choice,None,(abs(lc[-1]),yes,no))
    root=max(nodes);assert not nodes[root][0]
    weight={}
    for i,(_,rows,children) in nodes.items():
        if rows is not None:weight[i]=(1,len(rows))
        else:
            _,l,r=children
            weight[i]=(weight[l][0]+weight[r][0],weight[l][1]+weight[r][1])
    def select(i):
        children=nodes[i][2]
        if children is None or (weight[i][0]<=28 and weight[i][1]<=2200):
            roots.append(i);return
        _,p,q=children;select(p);select(q)
    select(root)
    assert len(roots)==len(set(roots))
    ns="Green17Bridge.FrontierSix.DPLL"
    common="\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nopen Green17Bridge.Sparse\n\n"
    (args.out/"F6Case.lean").write_text(f"import F6UnitCore\nnamespace {ns}\n"+
        "def child6 : List (Literal Nat) := "+lean_list(lit(x) for x in cube)+"\n"+
        "def under (revPath : List (Literal Nat)) := revPath ++ child6\n"+
        f"end {ns}\n")
    visited=set()
    def produce(i,buf,external,top=None):
        if i in external:return external[i]
        assert i not in visited;visited.add(i)
        choice,rows,fork=nodes[i]
        name="closed" if i==top else f"p{i-boundary}"
        if rows is not None:
            rn=f"rows{i-boundary}";buf.append(f"private def {rn} : List Origin := "+lean_list(rows)+"\n")
            buf.append(f"{'theorem' if i==top else 'private theorem'} {name} : Excluded ({guard(choice)}) :=\n"+
              f"  of_rows ({guard(choice)}) {rn} (by decide +kernel)\n")
        else:
            v,y,n=fork;yp=produce(y,buf,external);np=produce(n,buf,external)
            buf.append(f"{'theorem' if i==top else 'private theorem'} {name} : Excluded ({guard(choice)}) :=\n"+
              f"  fork ({guard(choice)}) {v-1} {yp} {np}\n")
        return name
    mods=[];external={}
    for j,part in enumerate(roots):
        mod=f"F6Group{j:02}";grp=f"Group{j:02}";mods.append(mod);body=[]
        produce(part,body,{},top=part)
        (args.out/(mod+".lean")).write_text(f"import F6Case\nnamespace {ns}.{grp}\n"+common+
           "\n".join(body)+f"\nend {ns}.{grp}\n")
        external[part]=grp+".closed"
    buf=[];produce(root,buf,external,top=root)
    assert visited==set(nodes)
    (args.out/"F6Closed.lean").write_text("".join("import "+m+"\n" for m in mods)+
        f"namespace {ns}\n"+common+"\n".join(buf)+
        "\ntheorem historical6_rTTTTT_excluded (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)\n"+
        "    (hc : MatchesCube f child6) : False := closed f hs hc\n"+
        "#print axioms historical6_rTTTTT_excluded\n"+f"end {ns}\n")
    suite=["KernelBridge","ResidualCases","SparseCore","F6UnitCore","F6Case"]+mods+["F6Closed"]
    (args.out/"modules.txt").write_text("\n".join(suite)+"\n")
    generated={k.name:sha(k.read_bytes()) for k in sorted(args.out.glob("F6*.lean"))}
    result={"input_rup_sha256":sha(source),"frontier_sha256":sha(original),"path":"rTTTTT",
        "full_original_formula":"0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729",
        "input_steps":len(steps),"input_hints":sum(len(a) for _,a in steps),"original_cube":cube,
        "kernel_terminal_conflicts":len(row_sizes),"kernel_binary_splits":len(steps)-len(row_sizes),
        "retained_unit_rows":sum(row_sizes),"max_unit_rows":max(row_sizes),"standalone_groups":len(roots),
        "generated":generated}
    (args.out/"source-binding.json").write_text(json.dumps(result,indent=2)+"\n")
    files=sorted(args.out.glob("*.lean"))+ [args.out/"modules.txt",args.out/"source-binding.json"]
    with open(args.out/"kernel-source.tar.gz","wb") as f:
        with gzip.GzipFile(fileobj=f,mode="wb",mtime=0) as compressed:
            with tarfile.open(fileobj=compressed,mode="w") as archive:
                for path in files:
                    raw=path.read_bytes();t=tarfile.TarInfo(path.name);t.size=len(raw);t.mtime=0;archive.addfile(t,io.BytesIO(raw))
    print(json.dumps({k:v for k,v in result.items() if k!="generated"}),flush=True)

if __name__=="__main__":main()
