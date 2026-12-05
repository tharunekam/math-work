"""Materialize the terminal witnesses and verify the complete Lean dependency closure."""
import argparse,gzip,hashlib,heapq,json,subprocess,sys
from pathlib import Path

def git(data):return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def require(x,s):
    if not x:raise ValueError(s)

def build(packet,out):
    known=json.loads((packet/"index.json").read_bytes())["rows"]
    archives=[packet/f"FourteenCase{r['index']:03d}.tar.gz" for r in known]
    require(len(archives)==138 and all(git(p.read_bytes())==r["archive_git_blob"] for p,r in zip(archives,known)),"incomplete raw archive")
    subprocess.run([sys.executable,str(packet/"materialize_degree_frontier.py"),str(out),*map(str,archives),"--expected-roster",str(packet/"frontier138.json"),"--reuse-pilot","--bitmap"],check=True)
    modules={}; edges={}; hashes={}; pending={}
    for origin,root in [("packet",packet),("generated",out)]:
        for p in sorted((root/"FleetHelpers").glob("*.lean")):
            stem=p.stem
            require(stem not in modules,"duplicate module "+stem)
            src=p.read_bytes();modules[stem]=(origin,"FleetHelpers/"+p.name);hashes[stem]=git(src)
            imported=[]
            for line in src.decode().splitlines():
                if line.startswith("import "):
                    for name in line.split()[1:]:
                        if name in ("Init","Std"):continue
                        require(name.startswith("FleetHelpers."),"unexpected external library "+name)
                        imported.append(name.removeprefix("FleetHelpers."))
            edges[stem]=sorted(set(imported))
    require(len(modules)==6769,"unexpected static plus generated module count")
    receipt=json.loads((packet/"receipts/pilot.json").read_bytes())
    for name,spec in receipt["sources"].items():
        require(hashes.get(name)==spec["source_git_oid"],"incorrect pinned pilot "+name)
    require(len(receipt["sources"])==42 and hashes.get("CoreDegreeCohort")=="77fc304c52cda39f5fdddeb5a0ab21e8916b53f0","incorrect support closure")
    children={x:[] for x in modules}
    for mod,deps in edges.items():
        require(set(deps)<=modules.keys(),"source closure gap at "+mod)
        pending[mod]=len(deps)
        for dep in deps: children[dep].append(mod)
    ready=[m for m in modules if not pending[m]];heapq.heapify(ready);order=[]
    while ready:
        mod=heapq.heappop(ready);order.append(mod)
        for nxt in children[mod]:
            pending[nxt]-=1
            if not pending[nxt]:heapq.heappush(ready,nxt)
    require(len(order)==len(modules),"cycle in source imports")
    reachable=set();todo=["Fourteen174Frontier"]
    while todo:
        m=todo.pop()
        if m in reachable:continue
        reachable.add(m);todo.extend(edges[m])
    require(reachable==set(modules),"unreachable sources in verification packet")
    lines=["\t".join([str(i),m,modules[m][0],modules[m][1],hashes[m],",".join(edges[m])]) for i,m in enumerate(order)]
    blob=("order\tmodule\torigin\trelative_path\tgit_blob\tprerequisites\n"+"\n".join(lines)+"\n").encode()
    (out/"dependency-order.tsv").write_bytes(blob)
    precomputed=packet/"dependency-order.tsv.gz"
    if precomputed.exists(): require(gzip.decompress(precomputed.read_bytes())==blob,"dependency order does not reproduce")
    return blob

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("packet",type=Path);p.add_argument("out",type=Path)
    args=p.parse_args();b=build(args.packet,args.out)
    print("COMPLETE_DEPENDENCY_ORDER",len(b.splitlines())-1,git(b),hashlib.sha256(b).hexdigest())
