"""Measure positive graph subproblems below the root of a complete named certificate."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path

from stream_certificate import Reader,verify_archive


def reference(action):
    if isinstance(action,int):return action
    if isinstance(action,dict) and "row" in action:return action["row"]
    return None


def split_roots(archive,limit=2400,max_depth=4):
    validated=verify_archive(archive)
    with gzip.open(archive,"rt") as stream:
        reader=Reader(stream)
        header=reader.header
        rows=list(reader)
    initial=reference(header["root"])
    if initial is None:raise ValueError("the starting placement was already terminal")
    children=[sorted({q for a in row[4] if (q:=reference(a)) is not None}) for row in rows]
    def closure(start):
        seen=set()
        todo=[start]
        while todo:
            n=todo.pop()
            if n in seen:continue
            seen.add(n)
            for child in children[n]:
                if child>=n:raise ValueError("nondecreasing dependency")
                if child not in seen:todo.append(child)
        return seen
    expands={}
    stopped={}
    def walk(i,depth):
        if i in expands or i in stopped:return
        reachable=closure(i)
        if len(reachable)<=limit or depth==max_depth:
            n,edges,pivot,seen,_=rows[i]
            stopped[i]={"index":i,"positive_order":n,"positive_edges":edges,"kernel_rows":len(reachable),"depth":depth}
            return
        n,edges,pivot,seen,actions=rows[i]
        transitions=[]
        for j,act in enumerate(actions):
            if act is None:continue
            child=reference(act)
            record={"to":j,"fresh":j==n}
            if child is not None:
                record.update(child=child,child_order=rows[child][0],child_edges=rows[child][1],
                              labels=list(range(rows[child][0])) if isinstance(act,int) else act["labels"])
            else:
                record["terminal"]=act
            transitions.append(record)
        expands[i]={"index":i,"positive_order":n,"positive_edges":edges,"pivot":pivot,"seen":seen,
                    "kernel_rows":len(reachable),"depth":depth,"branches":transitions}
        for child in children[i]:walk(child,depth+1)
    walk(initial,0)
    return {"source_sha256":validated["sha256"],"guarantees":"conditional positive-subgraph frontiers; upstream Lean replay pending",
            "distance":header.get("distance"),"ear_mask":header.get("ear_mask"),
            "initial":header["root"],"original_rows":len(rows),"reachable_rows":len(closure(initial)),
            "limit":limit,"depth_limit":max_depth,"expansions":list(expands.values()),"leaf_seeds":list(stopped.values()),
            "largest_leaf":max((r["kernel_rows"] for r in stopped.values()),default=0),
            "sum_leaf_rows":sum(r["kernel_rows"] for r in stopped.values())}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("archive",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--limit",type=int,default=2400);p.add_argument("--depth",type=int,default=4)
    a=p.parse_args()
    result=split_roots(a.archive,a.limit,a.depth)
    a.out.write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    print(result["original_rows"],len(result["expansions"]),len(result["leaf_seeds"]),result["largest_leaf"],result["sum_leaf_rows"])
