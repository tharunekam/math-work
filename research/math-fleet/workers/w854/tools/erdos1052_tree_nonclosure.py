"""Bound canonical closure from above using a complete physical tree and the two mandatory children.

A solution or a disproof file is treated as if it proved its target. Optional H3/H4
children are ignored. Failure of this deliberately optimistic test certifies actual
nonclosure. A positive test is inconclusive. Source polarity is resolved separately.
"""
import argparse
import functools
import json
from pathlib import Path
import re
import subprocess

PREFIX = "Erdos1052.erdos_1052"
LEAF = PREFIX + ".R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"

def scan(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args])
    entries = {}
    trees = {}
    for d in ("proofs", "reductions"):
        tree = git("rev-parse", "HEAD:"+d).decode().strip()
        all_rows = git("ls-tree", "-z", tree).split(b"\0")
        keep = {}
        for raw in all_rows:
            if not raw:
                continue
            meta, name = raw.split(b"\t",1)
            name = name.decode()
            if name == PREFIX+".lean" or name.startswith(PREFIX+"."):
                if name.endswith(".lean"):
                    keep[name[:-5]] = meta.split()[2].decode()
        entries[d] = keep
        trees[d] = {"tree": tree, "total": len(all_rows)-1, "family": len(keep)}
    proof, red = entries["proofs"], entries["reductions"]
    children = {}
    for name in red:
        m = re.fullmatch(r"(.+)\.R([0-9]{1,2})", name)
        if not m:
            raise ValueError(name)
        children.setdefault(m[1], []).append(name)
    @functools.lru_cache(None)
    def maybe(node):
        return node in proof or any(maybe(r+".H1") and maybe(r+".H2") for r in children.get(node,[]))
    chain = [PREFIX]
    for s in re.findall(r"\.R\d+\.H\d+",LEAF[len(PREFIX):]):
        chain.append(chain[-1]+s)
    assert chain[-1] == LEAF
    route = {}
    for node in chain:
        route[node] = {"optimistically_provable":maybe(node), "direct_blob":proof.get(node),
            "alternatives":{r:{q:maybe(r+"."+q) for q in ("H1","H2")} for r in children.get(node,[])}}
    subtrees = {n:{"proof":proof.get(n),"reductions":sorted(children.get(n,[]))} for n in chain}
    negatives = {}
    def explain(node):
        if maybe(node) or node in negatives: return
        negatives[node] = {}
        for r in children.get(node,[]):
            blocker = next(r+h for h in (".H1",".H2") if not maybe(r+h))
            negatives[node][r] = blocker
            explain(blocker)
    for node in chain:
        explain(node)
    return {"canonical":git("rev-parse","HEAD").decode().strip(),"trees":trees,
        "target":LEAF,"route":route,"physical":subtrees,"negative_witness":negatives,
        "certified_unclosed_ancestors":[n for n in chain if not maybe(n)],
        "requires_full_polarity_or_optional_child_resolution":[n for n in chain if maybe(n)],
        "scope":"A negative result proves nonclosure even if all physical proofs were positive and only H1/H2 were required. Positive results and sibling disproof status need the complete resolver."}, entries

if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("repo",type=Path)
    args.add_argument("output",type=Path)
    args.add_argument("full",type=Path)
    opts=args.parse_args()
    result, entries=scan(opts.repo)
    opts.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    opts.full.write_text(json.dumps(entries,separators=(",",":"))+"\n",encoding="utf-8")
    print(json.dumps({key:result[key] for key in ("canonical","trees","certified_unclosed_ancestors","requires_full_polarity_or_optional_child_resolution")}),flush=True)
