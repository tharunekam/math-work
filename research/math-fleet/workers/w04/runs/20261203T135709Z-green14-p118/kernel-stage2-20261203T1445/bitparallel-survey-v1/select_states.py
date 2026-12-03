"""Select one predeclared rank per octile, extract exact states and fit seven-point branch plans."""
import csv
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import time

HERE=Path(__file__).resolve().parent
FLEET=HERE.parents[1]/"fleet-w04"
V1=HERE.parent/"bitparallel-v1"
SRC=FLEET/"green14-check/archived-original-H4.lean"
TABLE=FLEET/"independent-leaf-replay/leaves.tsv"
REPLAY=FLEET/"independent-leaf-replay/replay.py"
PLANS=FLEET/"heuristic-diagnostic"
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    source=SRC.read_text();assert sha(SRC)=="8fd743d6b97aa4e1c9a85f3a17219b579a653c91c74b922bcc36afcb34d6ff15"
    replay=runpy.run_path(str(REPLAY)); replay["verify_encoding"](source)
    states=dict(replay["extract_leaves"](source,118))
    nodes={int(r["leaf"]):int(r["nodes"]) for r in csv.DictReader(TABLE.read_text().splitlines(),delimiter="\t") if r["first_red"]=="118"}
    assert set(states)==set(nodes) and len(nodes)==924 and sum(nodes.values())==41368311
    ranks=sorted(nodes,key=lambda p:(nodes[p],p))
    edges={int(c):(op,int(parent),int(p)) for c,op,parent,p in re.findall(r"^private def t118_(\d+) : State := (choose|erase) t118_(\d+) (\d+)$",source,re.M)}
    old={r["leaf"]:r for r in json.loads((V1/"states.json").read_text())["records"]}
    items=[]; strata=[]
    for bin_id in range(8):
        begin=bin_id*len(ranks)//8;end=(bin_id+1)*len(ranks)//8
        rank={0:0,4:len(ranks)//2,7:len(ranks)-1}.get(bin_id,(begin+end)//2)
        leaf=ranks[rank];red,possible=states[leaf]
        input_str=" ".join(map(str,[118,leaf,*replay["words"](red),*replay["words"](possible)]))+"\n"
        route=[];c=leaf
        while c:
            op,parent,point=edges[c];route.append([c,parent,op,point]);c=parent
        if leaf in old:
            assert set(old[leaf]["red"])==red and set(old[leaf]["possible"])==possible
            fit=old[leaf]["planner"]; how="reused original verified state/plan receipt"
        else:
            raw=subprocess.run([str(PLANS/"plan-search")],input=input_str,capture_output=True,text=True,check=True,timeout=120)
            fit=json.loads(raw.stdout);how="new native plan fit and independent native self-replay"
        assert fit["outcome"]=="closed" and fit["leaf"]==leaf and fit["p"]==118
        strata.append({"octile":bin_id+1,"begin_rank":begin,"end_rank_exclusive":end,"chosen_rank":rank,"count":end-begin})
        row={"octile":bin_id+1,"rank":rank,"leaf":leaf,"original_nodes":nodes[leaf],"path":list(reversed(route)),
             "red":sorted(red),"possible":sorted(possible),"planner_input_sha256":hashlib.sha256(input_str.encode()).hexdigest(),"planner_source":how,"planner":fit}
        items.append(row)
        (HERE/f"state-{leaf}.json").write_text(json.dumps(row,indent=2)+"\n")
        print("octile",bin_id+1,"rank",rank,"leaf",leaf,"original",nodes[leaf],"planned",fit["nodes"],flush=True)
    assert items[4]["leaf"]==1152 and items[7]["leaf"]==1343
    files=[SRC,TABLE,REPLAY,PLANS/"plan-search",PLANS/"plan.cpp",PLANS/"search.cpp",V1/"states.json",V1/"packed.py",V1/"adaptive.py"]
    (HERE/"selection.json").write_text(json.dumps({"source_hashes":{str(p.relative_to(HERE.parents[1])):sha(p) for p in files},
       "scope":"p=118 only","order":"original node count, then leaf ID","selection":"one leaf per equal-count rank stratum; minimum of first, upper median in fifth, maximum of last, arithmetic midpoint rank for others",
       "population":len(nodes),"old_total":sum(nodes.values()),"strata":strata,"leaves":[r["leaf"] for r in items]},indent=2)+"\n")
if __name__=="__main__":main()
