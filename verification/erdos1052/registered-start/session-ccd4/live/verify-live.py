"""Check the original 33-module hosted live-state receipt and the single doc change."""
from pathlib import Path
import json, hashlib, zipfile, re, sys
metadata, original, repaired, pins, output = map(Path, sys.argv[1:])
spec=json.loads(metadata.read_bytes())
want=json.loads(pins.read_bytes())
def need(ok, label):
    if not ok:
        raise ValueError(label)
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def read(z):
    need(len(z.namelist())==len(set(z.namelist())),"duplicated file")
    return {p:z.read(p) for p in z.namelist() if not p.endswith("/")}
def sources(raw):
    return {l.split()[1].removeprefix("candidate/"):l.split()[0] for l in raw["sources.sha256"].decode().splitlines()}
head="9510f08f84c57d3ff9df4397a5e90b760645e1be"
need(spec['digest']=="sha256:"+sha(repaired) and spec["size_in_bytes"]==repaired.stat().st_size,"new archive")
need(spec["workflow_run"]["id"]==48458851905 and spec["workflow_run"]["head_sha"]==head,"new run")
need(sha(original)=="b81c88f91f492409e293cba051eefb8d805621df0fe8125d0fb51dcce8b73a88","old archive")
with zipfile.ZipFile(original) as z: old=read(z)
with zipfile.ZipFile(repaired) as z: new=read(z)
need(old["candidate.sha"].decode().strip()=="c5f7cb9447816a214b4605bae52967de821ed46c" and
     new["candidate.sha"].decode().strip()==head,"candidate")
need(b"no module docstring" in old["WitegRegisteredLive.log"] and b"error:" in old["WitegRegisteredLive.log"],"old failure")
for path,token in {"upstream.sha":"688c48fe95ba7b37479061ef2a411c9549fb66c4",
    "formal.sha":"9097e2f90e66d2f6244209cb1c07f7120d17ec53","mathlib.sha":"0df444a360eaa60ab8c11dca51a86af692955474",
    "lean-version.txt":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"}.items():
    need(old[path]==new[path] and token in new[path].decode(),path)
before,after=sources(old),sources(new)
need(len(after)==33 and after=={k:v['sha256'] for k,v in want.items()} and set(before)==set(after),"all 33 source hashes")
need([n for n in after if before[n]!=after[n]]==["lemmas/WitegRegisteredLive.lean"],"source delta")
need(new["research.exit"].strip()==b"0","missing success")
allowed={"propext","Quot.sound","Classical.choice"}
audits={}
logs={}
for p in after:
    n=Path(p).stem
    raw=new[n+".log"]
    logs[n]=hashlib.sha256(raw).hexdigest()
    need(not any(x in raw for x in [b"sorryAx",b"error:",b"warning:"]),n)
    for decl, used in re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw.decode(),re.S):
        axioms={v.strip() for v in used.split(",") if v.strip()}
        need(axioms<=allowed,decl)
        audits[decl]=sorted(axioms)
for decl in ["WitegRegisteredLive.initial","WitegRegisteredBalance.from_registered",
             "WitegRegisteredStart.initial_state","OrdinaryProduct.from_registered"]:
    need(set(audits[decl])==allowed,decl)
summary={"run":48458851905,"job":148853803074,"candidate":head,"zip_sha256":sha(repaired),
         "artifact":spec["id"],"strict_compilations":33,"independent_kernel_invocations":0,
         "changed_input":"lemmas/WitegRegisteredLive.lean","change":"module documentation only",
         "axioms":audits,"compile_log_sha256":logs}
output.write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps({"candidate":head,"source_hashes":len(after),"named_audits":len(audits),"logs":len(logs)}))
