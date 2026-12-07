"""Reconstruct each packet from a full tree and check its ordered physical continuation list."""
import concurrent.futures
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

root=Path(sys.argv[1]).resolve(); verifier=Path(sys.argv[2]).resolve()
inputs=list(map(Path,sys.argv[3:6])); selected=list(map(int,sys.argv[6:]))
prior=json.loads((root/"original-41-roots.json").read_text())
assert len(prior)==len({x["id"] for x in prior})==41
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def encode_path(path):
    return " ".join(map(str,[len(path),*path]))
def check(seed):
    mark=seed["id"];d=root/str(mark)
    raw=(d/"full.bin").read_bytes();manifest=json.loads((d/"proof.json").read_bytes())
    assert sha(raw)==manifest["raw_sha256"] and len(raw)==manifest["size"]
    logs=[json.loads(s) for s in (d/"completed-packets.jsonl").read_text().splitlines()]
    by_path={tuple(r["path"]):r for r in logs}
    assert len(by_path)==len(logs) and [r["n"] for r in logs]==list(range(len(logs)))
    top=by_path[(1572,mark)]
    assert top["nodes"]==seed["checked_nodes"]==1000 and top["empty"]==seed["closed_leaves"]
    assert top["preorder"]==seed["preorder_prefix_sha256"] and top["open"]==seed["open_paths"]
    consumed=0;geometric_arcs=0;seen=set()
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);request_file=tmp/"requests"
        with request_file.open("w") as req:
            def consume(path):
                nonlocal consumed,geometric_arcs
                r=by_path[tuple(path)];index=r["n"];assert index not in seen;seen.add(index)
                data=raw[consumed:consumed+r["nodes"]];consumed+=len(data)
                assert len(data)==r["nodes"] and sha(data)==r["preorder"]
                name=tmp/f"tape-{index}";name.write_bytes(data)
                req.write(f'{name} {r["nodes"]} {r["empty"]} {len(r["open"])} {encode_path(path)}\n')
                for child in r["open"]:req.write(encode_path(child)+"\n")
                for child in r["open"]:
                    assert len(child)>len(path) and child[:len(path)]==path
                    geometric_arcs+=1;consume(child)
            consume([1572,mark])
        assert len(seen)==len(logs) and consumed==len(raw) and geometric_arcs==len(logs)-1
        result=subprocess.run([verifier,*inputs,str(mark),request_file],stdout=subprocess.PIPE,text=True,check=True)
    packets,nodes,leaves,arcs=map(int,result.stdout.split())
    assert packets==len(logs) and arcs==geometric_arcs and nodes==len(raw) and leaves==manifest["direct_cpp_replay"]["empty_groups"]
    return {"id":mark,"packets":packets,"physically_reconstructed_continuation_paths":arcs,"nodes":nodes,"leaves":leaves,"full_sha256":sha(raw)}
if __name__=="__main__":
    seeds=[s for s in prior if not selected or s["id"] in selected]
    assert len(seeds)==(len(set(selected)) if selected else 41)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(check,seeds):print(json.dumps(result,sort_keys=True),flush=True)

