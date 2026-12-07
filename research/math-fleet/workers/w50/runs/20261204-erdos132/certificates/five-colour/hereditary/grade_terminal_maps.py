"""Regenerate and check every labelled terminal map with unmodified stock Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

packet, reflection, out = map(lambda x:Path(x).resolve(),sys.argv[1:4])
n=int(sys.argv[4])
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def require(path,digest):
    assert sha(path)==digest,(path,sha(path),digest)
bank=packet/"hereditary"/"inputs.json"
traces=packet/"hereditary"/"profile-replay.json"
require(bank,"9d1befed2dd6c8eb527866ff2883861416d30991597feaab7887b9bcaaaf8087")
require(traces,"77af1e3480518efa008896a895688ad34dc8613ef0fb580329a500a2272e18ab")
raw=json.loads(bank.read_bytes())
models={int(k):dict(v) for k,v in raw["models"].items()}
entries=next(r["embeddings"] for r in json.loads(traces.read_bytes()) if r["n"]==n)
assert len(entries)=={7:3314,8:1121,9:445,10:140}[n]
def edge(n,i,j):
    if i>j:i,j=j,i
    return i*(2*n-i-1)//2+j-i-1
def pack(w):return sum(c<<(3*i) for i,c in enumerate(w))
def words(row):
    parent,spoke,signed,target,sites,hues=row
    prev=models[n-1][parent]
    large=[]
    for i in range(n-1):
        large.extend(prev[edge(n-1,i,j)] for j in range(i+1,n-1))
        spoke,colour=divmod(spoke,5)
        large.append(colour)
    assert spoke==0
    word=raw["excludedSeven"][str(target)] if signed else models[n][target]
    return f"({pack(word)},{pack(large)},⟨{sites},{hues}⟩)"
out.mkdir(parents=True,exist_ok=True)
rec={"arity":n,"cases":len(entries),"lean":subprocess.check_output(["lean","--version"],text=True).strip(),"sources":[]}
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in rec["lean"]
with tempfile.TemporaryDirectory() as l:
    root=Path(l)
    env=dict(os.environ,LEAN_PATH=str(root))
    def grade(name,must=()):
        src=root/(name+".lean")
        cmd=["lean","-j1","-o",name+".olean",src.name]
        proc=subprocess.run(cmd,env=env,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf-8",errors="replace")
        print(name,proc.returncode,proc.stdout,flush=True)
        (out/(name+".log")).write_text(proc.stdout,encoding="utf-8")
        item={"module":name,"source_sha256":sha(src),"command":cmd,"exit":proc.returncode}
        if proc.returncode==0:item["object_sha256"]=sha(root/(name+".olean"))
        rec["sources"].append(item)
        (out/"checker.json").write_text(json.dumps(rec,indent=2)+"\n",encoding="utf-8")
        proc.check_returncode()
        assert not re.search(r"\b(sorry|admit|native_decide|unsafe|axiom)\b",src.read_text(encoding="utf-8"))
        for th in must:
            lines=[s for s in proc.stdout.splitlines() if "'"+th+"'" in s]
            assert len(lines)==1 and "sorryAx" not in lines[0],(name,th,lines)
            if "depends on axioms:" in lines[0]:
                ac=set(re.findall(r"[\w.]+",lines[0].split("[")[1].split("]")[0]))
                assert ac<={"propext","Quot.sound","Classical.choice"},lines[0]
            else: assert "does not depend on any axioms" in lines[0]
    for name,folder,h in [
        ("ReflectedSparseCore",reflection,"d7d2fb0e34b1c43da0d2f97da4f55da7225e96dd4313935e28ed6c6ac0274932"),
        ("ReflectedGramCore",reflection,"246c2e7ec351edbc96a752f7fb75e84287c70702e1eb23c7ba3fe14915ea1fc4"),
        ("FiveColourEmbeddingCore",packet/"labelled-embeddings","949e2f2364905763197a7c4e7ef3059388d5ac56cec8a1c6ecc0ab187c2bd9fa")]:
        src=folder/(name+".lean");require(src,h);shutil.copy2(src,root/src.name);grade(name)
    for off in range(0,len(entries),40):
        name=f"Terminal{n}Page{off//40}"
        group=entries[off:off+40]
        lemma=f"Erdos132.FiveColourEmbedding.{name}.verified"
        data=",\n".join(words(r) for r in group)
        src=f"""import FiveColourEmbeddingCore

namespace Erdos132.FiveColourEmbedding.{name}
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def rows : List (Nat × Nat × Witness) := [
{data}]
theorem verified : rows.all (fun r => pins {n} 5 {n} 5 r.1 r.2.1 r.2.2) = true := by
  decide +kernel
end Erdos132.FiveColourEmbedding.{name}
#print axioms {lemma}
"""
        (root/(name+".lean")).write_text(src,encoding="utf-8",newline="\n");grade(name,[lemma])
    rec["result"]="PASS_ALL_TERMINAL_MAPS_IN_THIS_ARITY"
    (out/"checker.json").write_text(json.dumps(rec,indent=2)+"\n",encoding="utf-8")
