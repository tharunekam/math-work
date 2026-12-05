"""Compare the original inline reduction with its separately named transparent witness."""
from hashlib import sha256
from io import BytesIO
import json
import lzma
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import time
from zipfile import ZipFile

here=Path(__file__).resolve().parent
world=here.parent
sys.path.insert(0,str(world/"combined-certificate"))
from verify import ARCHIVE_ID, ARCHIVE_SHA, ORIGINAL_RUN, ROOT_OBJECT, COMMON_OBJECT, digest, fetch
sys.set_int_max_str_digits(0)
out=Path("stage").resolve()
out.mkdir()
src_path=next((world/"specialized-certificate").glob("*.lean"))
raw=src_path.read_bytes()
assert len(raw)==390009 and digest(raw)=="c242bbbc4254b85e591c7d1d316b39109284c13874bd11f4ffd99f70abe29cfb"
s=raw.decode()
lean=Path(sys.argv[1]).resolve()
version=subprocess.check_output([str(lean),"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
decls=re.findall(r"def b(\d+) := advance (\w+) (\d+) (\d+) \(by",s)
assert len(decls)==220 and all([int(i)==n and int(k)==n-1 and int(l)==1 for n,(i,old,k,l) in enumerate(decls,1)])
meta=json.loads(fetch(""))
assert meta["workflow_run"]["id"]==ORIGINAL_RUN and meta["digest"]=="sha256:"+ARCHIVE_SHA
ar=fetch("/zip")
assert digest(ar)==ARCHIVE_SHA and len(ar)==meta["size_in_bytes"]
with ZipFile(BytesIO(ar)) as z:
    for e in z.infolist():
        n=Path(e.filename).name
        if n.endswith(".olean"):
            assert re.fullmatch(r"[A-Za-z0-9_]+\.olean",n) and not (out/n).exists()
            (out/n).write_bytes(z.read(e))
for n,h in [("Common",COMMON_OBJECT),("Joined0x1899",ROOT_OBJECT)]:
    assert digest((out/(n+".olean")).read_bytes())==h
env=dict(os.environ,LEAN_PATH=str(out))
measure={}
def invoke(label,cmd,verbose=True):
    cmd=list(map(str,cmd))
    t=time.monotonic()
    r=subprocess.run(["/usr/bin/time","-o",label+".resources","-f","%M %U %S"]+cmd,cwd=out,env=env,
                     capture_output=True,text=True)
    rss,user,system=(out/(label+".resources")).read_text().splitlines()[-1].split()
    measure[label]=dict(command=cmd,exit=r.returncode,elapsed_seconds=round(time.monotonic()-t,3),peak_rss_kib=int(rss),
                        user_seconds=float(user),system_seconds=float(system),stdout_sha256=digest(r.stdout.encode()),
                        stderr=r.stderr,stdout=r.stdout[:2200] if verbose else None)
    print("W40_BINDING_CHECK "+json.dumps({label:measure[label]}),flush=True)
    (out/"checks.json").write_text(json.dumps(measure,indent=2)+"\n")
    if r.returncode or (label not in ["link-native"] and r.stderr) or "warning:" in r.stdout or "sorryAx" in r.stdout:
        raise ValueError(label+" "+r.stdout[:2500]+" "+r.stderr[:2500])
    return r.stdout
def compile(name,body):
    (out/(name+".lean")).write_text(body)
    invoke(name,[lean,"-j1","-DElab.async=false","-s","131072","-o",name+".olean",name+".lean"])
    measure[name]["source_sha256"]=digest(body.encode())
    measure[name]["object_sha256"]=digest((out/(name+".olean")).read_bytes())
a=s.index("namespace W40DisjointInitial\n")
b=s.index("end W40DisjointInitial\n",a)+len("end W40DisjointInitial\n")
start=s.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\ndef b1 :=",b)
compile("DisjointInitial","import Joined0x1899\n"+s[a:b]+"#print axioms W40DisjointInitial.good\n")
compile("BindingCommon","import DisjointInitial\n"+s[b:start]+"end W40WaveTape\n#print axioms W40WaveTape.advance\n")

scope="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"
finish=s.index(scope+"def b13 :=",start)
original=s[start:finish]
import hashlib
git_blob=hashlib.sha1(("blob "+str(len(raw))+"\0").encode()+raw).hexdigest()
assert git_blob=="b958fda110cf12f07334f53f0588ddd7b7d23a7b"
inline="import BindingCommon\nnamespace W40WaveTape\nopen W40Joint\n"+original+"end W40WaveTape\n"
def rhs(old,j):
    return f"W40TrieFastSweep.sweepFast ((W40RiceTape.span {j} 1).map W40Joint.read) W40WaveTape.mask {old}.val"
named="import BindingCommon\nnamespace W40Named\nopen W40WaveTape W40Joint\n"
for i in range(1,13):
    old="initial" if i==1 else f"b{i-1}"
    reference=f"def b{i} := advance {old} {i-1} 1 (by\n  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce)\n"
    assert scope+reference in original
    named+=scope+f"def p{i} : {{b : W40PackedBoard.Board // {rhs(old,i-1)} = b}} := by\n"
    named+="  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n"
    named+=f"def b{i} := advance {old} {i-1} 1 p{i}\n"
named+="end W40Named\n"
(out/"Inline.lean").write_text(inline)
(out/"Named.lean").write_text(named)
runs=[]
for n,module in enumerate(["Inline","Named","Named","Inline"],1):
    label=f"{n}-{module}"
    cmd=[lean,"-j1","-DElab.async=false","-s","131072","-o",module+".olean",module+".lean"]
    invoke(label,cmd)
    r=measure[label]
    r["module"]=module
    r["source_sha256"]=digest((out/(module+".lean")).read_bytes())
    obj=out/(module+".olean")
    r["object_sha256"]=digest(obj.read_bytes())
    r["object_bytes"]=obj.stat().st_size
    runs.append(r)
for mod in ["Inline","Named"]:
    assert len({r["object_sha256"] for r in runs if r["module"]==mod})==1

equality="""import Inline
import Named
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace W40Binding
open W40PackedBoard W40WaveTape
theorem equation {rs : List W40SharedWorlds.Region} (old : State rs) (i n : Nat)
    (p : {b : Board // W40TrieFastSweep.sweepFast ((W40RiceTape.span i n).map W40Joint.read) mask old.val = b}) :
    (advance old i n p).val = W40TrieFastSweep.sweepFast ((W40RiceTape.span i n).map W40Joint.read) mask old.val := p.property.symm
theorem e0 : initial.val = initial.val := rfl
"""
for i in range(1,13):
    oldI="W40WaveTape.initial" if i==1 else f"W40WaveTape.b{i-1}"
    oldN="W40WaveTape.initial" if i==1 else f"W40Named.b{i-1}"
    equality+=f"theorem inline{i} : W40WaveTape.b{i}.val = {rhs(oldI,i-1)} := by\n"
    equality+=f"  unfold W40WaveTape.b{i}\n  first | exact equation {oldI} {i-1} 1 _ | rfl\n"
    equality+=f"theorem named{i} : W40Named.b{i}.val = {rhs(oldN,i-1)} := W40Named.p{i}.property.symm\n"
    act=f"(fun b => W40TrieFastSweep.sweepFast ((W40RiceTape.span {i-1} 1).map W40Joint.read) mask b)"
    equality+=f"theorem e{i} : W40WaveTape.b{i}.val = W40Named.b{i}.val :=\n"
    equality+=f"  inline{i}.trans ((congrArg {act} e{i-1}).trans named{i}.symm)\n"
equality+="end W40Binding\n#print axioms W40Binding.e12\n"
compile("Equivalence",equality)
assert "W40Binding.e12" in measure["Equivalence"]["stdout"]
data="""import Equivalence
def main : IO Unit := do
  let a := W40WaveTape.b12.val
  let b := W40Named.b12.val
  unless a.width == 17329 && b.width == 17329 do throw (IO.userError "wrong number of worlds")
  let visits := (List.range 12).foldl (fun n i => n+(W40RiceTape.span i 1).length) 0
  unless visits == 2880 do throw (IO.userError "incorrect visit count")
  unless (List.range 2080).all (fun k => W40MaskTrie.get a.bits k == W40MaskTrie.get b.bits k) do
    throw (IO.userError "signed columns disagree")
  IO.println "12 identical stages, 2880 original visits, 17329 worlds and 2080 final signed columns"
"""
(out/"Census.lean").write_text(data)
invoke("census",[lean,"--run","Census.lean"])
result={"candidate_sha256":digest(raw),"candidate_bytes":len(raw),"candidate_git_blob":git_blob,
        "authenticated_candidate_commit":"2213a5e3d940de7a5015e09231bf3ab5aa54cc94",
        "inline_declarations_sha256":digest(original.encode()),"source_stages":len(decls),"checked_stages":12,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"git_head":os.environ["GITHUB_SHA"],"lean_version":version,
        "runs":runs,"separate_verification":{k:measure[k] for k in ["DisjointInitial","BindingCommon","Equivalence","census"]},
        "scope":"First 12 unmodified physical inline declarations and independent transparent named-witness equivalents. Four fresh Lean processes in Inline–Named–Named–Inline order on one runner. Timed modules contain stage declarations only. The input uses a shared precompiled balanced seed and specialized replay core. Twelve exact stage equalities and the final census are checked separately."}
(out/"verified.json").write_text(json.dumps(result,indent=2)+"\n")
print("W40_BINDING_FINAL "+json.dumps(result,separators=(",",":")),flush=True)
