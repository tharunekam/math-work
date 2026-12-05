"""Replay every stored literal chain and split it into independently checkable blocks."""
from argparse import ArgumentParser
from hashlib import sha256
import errno
import time
import os
import gzip
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"search"))
from annotate_cnf import build,dimacs

FORMULA="c34b00639a2e90c6dffaf41cb919505e853220b15970b2b32ea17da98246d133"
GRAPH="c46852f8ba38d0c862df728d7075aec15541d7d6120c1d63dfe98d02e9b726d3"


def write_complete(path, data):
    tmp=path.with_suffix(path.suffix+".staging")
    while True:
        try:
            with tmp.open("wb") as f:
                f.write(data);f.flush();os.fsync(f.fileno())
            tmp.replace(path)
            return
        except OSError as exc:
            if exc.errno!=errno.ENOSPC:raise
            tmp.unlink(missing_ok=True)
            time.sleep(4)


def bits(row):
    positive=negative=0
    for v in row:
        if v>0:positive|=1<<(v-1)
        else:negative|=1<<(-v-1)
    return positive,negative


def resolve(a,b):
    positive=a[0]&b[1]
    negative=b[0]&a[1]
    assert (positive.bit_count()+negative.bit_count())==1
    if positive:
        return ((a[0]^positive)|b[0],a[1]|(b[1]^positive))
    return ((b[0]^negative)|a[0],b[1]|(a[1]^negative))


def digest(data):
    return sha256(json.dumps(data,separators=(",",":")).encode()).hexdigest()


def emit(start,chains,values,index,output,last):
    incoming=sorted({r for row in chains for r in row if r<start})
    m=len(incoming)
    positions={v:i for i,v in enumerate(incoming)}
    def local(x):return positions[x] if x<start else m+x-start
    local_chains=[[local(j) for j in row] for row in chains]
    selected=[values[j] for j in incoming]+values[start:start+len(chains)]
    meta=dict(index=index,first=start,inputs=m,learned=len(chains),resolutions=sum(len(r)-1 for r in chains),
              ids_sha256=digest(incoming),vectors_sha256=digest(selected),parents_sha256=digest(local_chains))
    if output is not None:
        name=f"ResolutionBlock{index:04d}"
        out=["import ResolutionWindows","",f"namespace Erdos142Interval90.{name}",
             "open Erdos142Interval90.Resolution","set_option maxHeartbeats 0","set_option maxRecDepth 65536","",
             "def vectors : Array Clause := #[",",\n".join(f"  ({a},{b})" for a,b in selected)+"]",
             "def get (i : Nat) : Clause := vectors[i]?.getD taut","",
             "def chains : Array (List Nat) := #[",",\n".join("  "+str(row) for row in local_chains)+"]",
             f"def parents (i : Nat) : List Nat := chains[i-{m}]?.getD []",""]
        windows=[]
        for i in range(0,len(chains),4):
            size=min(4,len(chains)-i)
            ident=f"step{i:03}"
            out.extend([f"private theorem {ident} : Window (checkedAt get parents) {m+i} {m+i+size} :=",
                        f"  window_of_all _ {m+i} {size} (by decide +kernel)",""])
            windows.append(ident)
        def stitch(xs):
            if len(xs)==1:return xs[0]
            n=len(xs)//2
            return f"(join_windows {stitch(xs[:n])} {stitch(xs[n:])})"
        stop=m+len(chains)
        out.extend([f"theorem sound {{v : Valuation}} (prior : ∀ i < {m}, Sat v (get i)) :",
                    f"    ∀ i < {stop}, Sat v (get i) :=",f"  append_checked prior {stitch(windows)}","#print axioms sound",""])
        if last:
            assert selected[-1]==(0,0)
            out.extend([f"theorem refutes {{v : Valuation}} (prior : ∀ i < {m}, Sat v (get i)) : False := by",
                        f"  have contradiction := sound prior {stop-1} (by decide)",
                        f"  have zero : get {stop-1} = (0,0) := by decide +kernel",
                        "  rw [zero] at contradiction","  exact empty_unsat v contradiction","#print axioms refutes",""])
        out.append(f"end Erdos142Interval90.{name}\n")
        output.mkdir(parents=True,exist_ok=True)
        source=output/(name+".lean");write_complete(source,"\n".join(out).encode())
        meta["source_sha256"]=sha256(source.read_bytes()).hexdigest()
        write_complete(output/(name+".json"),(json.dumps(dict(meta,global_inputs=incoming),indent=2)+"\n").encode())
    return meta


def run(archive,size,output,selected):
    masks=[int(s.split()[0]) for s in (HERE.parent/"search/odd-maxima23.tsv").read_text().splitlines()]
    tags,clauses=build(45,23,masks)
    assert sha256(dimacs(tags,clauses)).hexdigest()==FORMULA
    values=[bits(row) for _,row in clauses]
    first=len(values);pending=[];total=0;graph=sha256();records=[]
    with gzip.open(archive) as lines:
        for line in lines:
            graph.update(line)
            chain=json.loads(line)
            assert chain and all(0<=i<len(values) for i in chain)
            val=values[chain[0]]
            for j in chain[1:]:val=resolve(val,values[j])
            values.append(val);pending.append(chain);total+=len(chain)-1
            if len(pending)==size:
                i=len(records)
                records.append(emit(first,pending,values,i,output if i in selected else None,False))
                first+=size;pending=[]
    assert graph.hexdigest()==GRAPH and total==5525286 and len(values)==6268+139014 and values[-1]==(0,0)
    if pending:
        i=len(records)
        records.append(emit(first,pending,values,i,output if i in selected else None,True))
    selected_reports=[r for r in records if r['index'] in selected]
    assert {r['index'] for r in selected_reports}==selected
    common=[{k:v for k,v in r.items() if k!='source_sha256'} for r in records]
    sizes=[r['inputs'] for r in records]
    return dict(archived_graph_sha256=GRAPH,formula_sha256=FORMULA,block_size=size,blocks=len(records),
                resolved=total,derived=len(values)-6268,empty_clause_id=len(values)-1,
                crossing_references=sum(sizes),max_block_inputs=max(sizes),blocks_sha256=digest(common),
                selected_blocks=selected_reports)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__);parser.add_argument("archive",type=Path);parser.add_argument("out",type=Path)
    parser.add_argument("--size",type=int,default=32);parser.add_argument("--select",type=int,nargs="+",required=True)
    args=parser.parse_args()
    result=run(args.archive,args.size,args.out,set(args.select))
    print(json.dumps(result,indent=2),flush=True)
