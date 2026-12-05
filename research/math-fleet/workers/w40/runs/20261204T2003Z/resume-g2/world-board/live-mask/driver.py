"""Verify and time retiring contradictory worlds in a pinned 220-piece geometric schedule."""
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
    print("W40_LIVE_CHECK "+json.dumps({label:measure[label]}),flush=True)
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
compile("LiveCore","import DisjointInitial\n"+s[b:start]+"end W40WaveTape\n#print axioms W40WaveTape.advance\n")
dump="""import LiveCore
def dump : W40MaskTrie.Trie → List String → List String
  | .empty, xs => "-" :: xs
  | .node n l r, xs => toString n :: dump l (dump r xs)
def main : IO Unit := do
  for cell in dump W40DisjointInitial.normalized.bits [] do IO.println cell
"""
(out/"Dump.lean").write_text(dump)
seed=invoke("seed-export",[lean,"--run","Dump.lean"],False)
def literal(name,trace,imp):
    it=iter(trace.splitlines())
    defs=[]
    def go(i,tag):
        val=next(it)
        if val=="-":
            return ".empty"
        n=int(val)
        left=go(i+1,tag+"l")
        right=go(i+1,tag+"r")
        expr="(.node "+hex(n)+" "+left+" "+right+")"
        if i%3==0:
            defs.append("def "+tag+" : W40MaskTrie.Trie := "+expr)
            return tag
        return expr
    root=go(0,"root")
    assert next(it,None) is None
    return imp+"\nnamespace "+name+"\n"+"\n".join(defs)+"\ndef board : W40PackedBoard.Board := ⟨17329,"+root+"⟩\nend "+name+"\n"
seed_src=literal("LiveSeed",seed,"")
compile("SeedBinding","import LiveCore\n"+seed_src+"\nset_option maxRecDepth 100000 in\nexample : LiveSeed.board = W40DisjointInitial.normalized := by rfl\n")
nat_src="import Init\n"+s.split("\n",1)[1].split("namespace W40SeedUnion\n",1)[0]+s[s.index("namespace W40RiceTape\n"):s.index("namespace W40WaveTape\n")]+seed_src+(here/"Native.lean.in").read_text()
(out/"LiveNative.lean").write_text(nat_src)
invoke("emit-native",[lean,"-j1","-DElab.async=false","-s","131072","-c","LiveNative.c","LiveNative.lean"])
invoke("link-native",[lean.with_name("leanc"),"-O3","-o","live-native","LiveNative.c"])
times={n:[] for n in (0,8,16,32)}
slabs={}
raw_slabs={}
for rep,order in enumerate([(0,8,16,32),(32,16,8,0),(8,0,32,16)],1):
    for k in order:
        stdout=invoke("replay-"+str(rep)+"-"+str(k),[out/"live-native",k],False)
        ns=int(re.search(r"^TIMING \d+ (\d+)$",stdout,re.M)[1])
        masks=[(int(i),int(v)) for i,v in re.findall(r"^SLAB \d+ (\d+) (\d+)$",stdout,re.M)]
        assert masks[-1]==(220,0)
        if k:
            assert masks[0][0]==0 and all((before|after)==before for (_,before),(_,after) in zip(masks,masks[1:]))
        counts=[(i,v.bit_count()) for i,v in masks]
        if k in slabs:
            assert slabs[k]==counts
        raw_slabs[k]=masks
        slabs[k]=counts
        times[k].append(ns)
for k in [8,16,32]:
    (out/("preset-"+str(k)+".txt")).write_text("\n".join(str(v) for _,v in raw_slabs[k][:-1]))
mask_packet={str(k):[(i,hex(v)) for i,v in raw_slabs[k]] for k in [8,16,32]}
(out/"slab-masks.json.xz").write_bytes(lzma.compress(json.dumps(mask_packet,separators=(",",":")).encode()))
preset_times={k:[] for k in [8,16,32]}
for rep,order in enumerate([(8,16,32),(32,8,16),(16,32,8)],1):
    for k in order:
        output=invoke("frozen-"+str(rep)+"-"+str(k),[out/"live-native",k,"preset"],False)
        n=int(re.search(r"^TIMING \d+ (\d+)$",output,re.M)[1])
        observed=[(int(i),int(v)) for i,v in re.findall(r"^SLAB \d+ (\d+) (\d+)$",output,re.M)]
        assert observed==raw_slabs[k]
        preset_times[k].append(n)
profile={"candidate_sha256":digest(raw),"source_bytes":len(raw),"seed_structural_equality":"SeedBinding",
         "seed_trace_sha256":digest(seed.encode()),"native_source_sha256":digest(nat_src.encode()),
         "native_executable_sha256":digest((out/"live-native").read_bytes()), "pieces":len(decls),"total_worlds":17329,
         "timing_ns":times,"preset_timing_ns":preset_times,"preset_medians_ns":{k:statistics.median(v) for k,v in preset_times.items()},
         "slab_masks_archive_sha256":digest((out/"slab-masks.json.xz").read_bytes()),"medians_ns":{k:statistics.median(v) for k,v in times.items()},
         "slab_live_counts":slabs,"head":os.environ["GITHUB_SHA"],"run_id":int(os.environ["GITHUB_RUN_ID"]),"version":version}
(out/"native-profile.json").write_text(json.dumps(profile,indent=2)+"\n")
print("W40_LIVE_NATIVE "+json.dumps(profile,separators=(",",":")),flush=True)
invoke("late-capture",[out/"live-native",16,"capture"],False)
compile("LiveSound",(here/"LiveSound.lean").read_text())
old=(out/"masked-start.trace").read_text()
nxt=(out/"masked-next.trace").read_text()
u=int((out/"masked-start.mask").read_text())
assert u.bit_count()==dict(slabs[16])[192]
compile("LateBoundary",literal("LateOld",old,"import LiveSound")+"\n"+literal("LateNext",nxt,""))
options="set_option maxRecDepth 100000\nset_option maxHeartbeats 100000000\n"
compile("LateMask","import LateBoundary\n"+options+"namespace LateMask\ndef u := "+hex(u)+"\ntheorem exact_mask : W40Live.live LateOld.board = u := by rfl\nend LateMask\n")
for name,mask in [("LateAll","W40WaveTape.mask"),("LateLive","LateMask.u")]:
    lean_src="import LateMask\n"+options+"namespace "+name+"\nopen W40PackedBoard\n"
    lean_src+="def next : {b : Board // W40TrieFastSweep.sweepFast ((W40RiceTape.span 192 1).map W40Joint.read) "+mask+" LateOld.board = b} := by\n  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n"
    lean_src+="end "+name+"\n#print axioms "+name+".next\n"
    compile(name,lean_src)
compile("LateCheck","import LateLive\n"+options+"theorem exact_genuine_late_output : LateLive.next.val = LateNext.board := by rfl\n#print axioms exact_genuine_late_output\n")
result={"profile":profile,"measurements":measure,"late_stage":193,"late_live_prefix_mask_sha256":digest(str(u).encode()),
        "late_input_trace_sha256":digest(old.encode()),"late_output_trace_sha256":digest(nxt.encode()),
        "scope":"The initial native seed has exact kernel structural equality to the original balanced seed. The full 220-piece closed replay is checked by compiled native execution, not a single-file kernel verdict. Late stage 193 has an independently kernel-checked transition from the exported masked-schedule cutpoint."}
(out/"verified.json").write_text(json.dumps(result,indent=2)+"\n")
print("W40_LIVE_FINAL "+json.dumps({"profile":profile,"late":{k:measure[k] for k in ["LateMask","LateAll","LateLive","LateCheck","LiveSound"]}},separators=(",",":")),flush=True)
