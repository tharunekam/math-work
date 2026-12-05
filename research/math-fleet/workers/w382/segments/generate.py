"""Generate a shared exact clause table, independent segment checks, and a compositional join."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"pages"))
from partition_replay import bits,resolve

OPEN="open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.Resolution"
OPTIONS=["set_option maxHeartbeats 0","set_option maxRecDepth 65536"]

def chain(items,op):
    if len(items)==1:return items[0]
    n=len(items)//2
    return f"({op} {chain(items[:n],op)} {chain(items[n:],op)})"


def write(build,name,lines):
    content="\n".join(lines)+"\n"
    if hasattr(build,"write_source"):
        build.write_source(name,content)
    else:
        (build/(name+".lean")).write_text(content)
    return name


def sources(build,prefix,values,chunk):
    ns="Erdos142Interval90."+prefix
    blocks=[]
    for start in range(0,len(values),chunk):
        name=prefix+f"Values{start//chunk:04}"
        data_name=f"block{start//chunk:04}"
        write(build,name,["import ResolutionSegments",f"namespace {ns}",OPEN,
             f"def {data_name} : Array Clause := #[",",\n".join(f"  ({a},{b})" for a,b in values[start:start+chunk])+"]",f"end {ns}"])
        blocks.append((start,name,data_name))
    def select(ranges):
        if len(ranges)==1:
            k,_,v=ranges[0]
            return f"{v}[i-{k}]?.getD taut"
        n=len(ranges)//2
        return f"(if i < {ranges[n][0]} then {select(ranges[:n])} else {select(ranges[n:])})"
    table=prefix+"Table"
    write(build,table,["import "+n for _,n,_ in blocks]+[f"namespace {ns}",OPEN,
                    "def table (i : Nat) : Clause := "+select(blocks),f"end {ns}"])
    return [name for _,name,_ in blocks]+[table]


def segment(build,prefix,start,chains,group):
    name=prefix+f"Segment{group:04}"
    ns="Erdos142Interval90."+prefix;local="Part"+str(group)
    stop=start+len(chains)
    lines=["import "+prefix+"Table","",f"namespace {ns}.{local}",OPEN,*OPTIONS,
           "def hints : Array (List Nat) := #[",",\n".join("  "+str(c) for c in chains)+"]",
           f"def parents (i : Nat) := hints[i-{start}]?.getD []",""]
    windows=[]
    for j in range(0,len(chains),4):
        lo=start+j;num=min(4,stop-lo);ident=f"window{j:04}"
        lines.extend([f"private theorem {ident} : Window (checkedAt table parents) {lo} {lo+num} :=",
                      f"  window_of_all _ {lo} {num} (by decide +kernel)"])
        windows.append(ident)
    lines+=[f"theorem sound : Segment table {start} {stop} :=",
            f"  segment_of_window parents {chain(windows,'join_windows')}","#print axioms sound",f"end {ns}.{local}"]
    write(build,name,lines);return name,local+".sound"


def sample(build):
    from annotate_cnf import build as formula
    _,clauses=formula(10,8,[951]);f=len(clauses)
    vals=[bits(row) for _,row in clauses];assert f==204
    chains=json.loads(gzip.decompress((HERE.parent/"cnf/sample-chains.json.gz").read_bytes()))
    for row in chains:
        c=vals[row[0]]
        for j in row[1:]:c=resolve(c,vals[j])
        vals.append(c)
    assert vals[-1]==(0,0) and len(chains)==29
    p="SegmentedTen";ns="Erdos142Interval90."+p
    names=sources(build,p,vals,32)
    parts=[segment(build,p,f+i,chains[i:i+4],i//4) for i in range(0,len(chains),4)]
    names.extend(n for n,_ in parts)
    root=p+"Complete";stop=len(vals)
    lines=["import "+n for n,_ in parts]+["import CatalogueSample","",f"namespace {ns}",OPEN,
          "open Erdos142Interval90.CatalogueSample",*OPTIONS,"",
          f"theorem joined : Segment table {f} {stop} := {chain([d for _,d in parts],'combine_segments')}",
          f"private theorem initial : Window (fun i => table i == fromFormula f i) 0 {f} :=",
          f"  window_of_all _ 0 {f} (by decide +kernel)","",
          "theorem unsat : f.Unsat := by","  intro v","  cases h : f.eval v with","  | false => rfl","  | true =>",
          "    exfalso",f"    apply refute_by_segments joined (node := {stop-1}) (by decide) (by decide +kernel)",
          f"    exact original_window (n := {f}) table h (by decide +kernel) initial","",
          "theorem covered {s : Nat → Bool} (free : Free s 10) (enough : 8 ≤ count s 0 10) :",
          "    ∃ m ∈ supports, Contains s 10 m :=",
          "  cover_rows_of_unsat rows tags (by decide +kernel) unsat free enough",
          "#print axioms unsat","#print axioms covered",f"end {ns}"]
    write(build,root,lines);names.append(root)
    return names


if __name__=="__main__":
    dest=Path(sys.argv[1]);dest.mkdir(exist_ok=True,parents=True)
    print(json.dumps(sample(dest)))
