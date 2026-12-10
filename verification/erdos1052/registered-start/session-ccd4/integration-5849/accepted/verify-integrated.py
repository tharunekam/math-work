"""Inspect a hosted 5849 evidence ZIP against the frozen inputs and the local rebuilt packet.

Arguments: provider-metadata.json, original.zip, locally derived directory, output directory.
No member is executed. The native objects themselves do not ship in this archive.
"""
from pathlib import Path
from hashlib import sha256
import io, json, re, sys, tarfile, zipfile

meta_path, zip_path, local, out = map(Path, sys.argv[1:])
meta=json.loads(meta_path.read_bytes())
head="9510f08f84c57d3ff9df4397a5e90b760645e1be"
allowed={"propext","Quot.sound","Classical.choice"}
def need(test, cause):
    if not test:
        raise ValueError(str(cause))
def digest(raw):
    return sha256(raw).hexdigest()
def save(name, data):
    (out/name).write_text(json.dumps(data,indent=2)+"\n")

out.mkdir(exist_ok=True,parents=True)
data=zip_path.read_bytes()
need(len(data)==meta["size_in_bytes"] and "sha256:"+digest(data)==meta["digest"],"ZIP identity")
need(meta["workflow_run"]["head_sha"]==head and meta["workflow_run"]["id"]==48458852044,"run")
with zipfile.ZipFile(io.BytesIO(data)) as z:
    need(len(set(z.namelist()))==len(z.namelist()),"duplicate ZIP names")
    need(sum(i.file_size for i in z.infolist())<100_000_000,"unexpected archive size")
    raw={n:z.read(n) for n in z.namelist() if not n.endswith("/")}
pins={"candidate":head,"upstream":"688c48fe95ba7b37479061ef2a411c9549fb66c4",
      "formal":"9097e2f90e66d2f6244209cb1c07f7120d17ec53","mathlib":"0df444a360eaa60ab8c11dca51a86af692955474"}
for name,value in pins.items():
    need(raw[name+".sha"].decode().strip()==value,name)
version=raw["lean-version.txt"].decode().strip()
need("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,"Lean version")
def packet(path): return raw["derived-packet/"+path]
for p in local.rglob("*"):
    if p.is_file() and p.name not in ("registered-5849-inputs.json","registered-5849-sources.tar.gz","source-bindings-ccd4.json"):
        need(packet(p.relative_to(local).as_posix())==p.read_bytes(),p)
for f in ["registered-5849-inputs.json","registered-5849-sources.tar.gz"]:
    need(packet("frozen-input/"+f)==(local/"frozen-input"/f).read_bytes(),f)
def members(data):
    with tarfile.open(fileobj=io.BytesIO(data),mode="r:gz") as tar:
        entries=tar.getmembers()
        need(len(entries)==305 and all(m.isfile() for m in entries),"not 305 regular files")
        return {m.name:tar.extractfile(m).read() for m in entries}
name="registered-5849-sources.tar.gz"
sources=members(packet(name))
need(len(sources)==305 and sources==members((local/name).read_bytes()),"local/remote source mismatch")
orig=members(packet("frozen-input/"+name))
need(sorted(n for n in orig if sources[n]!=orig[n])==["WitegRegisteredBalance.lean","WitegRegisteredStart.lean"],"source delta")
report=json.loads(raw["receipts/registered-5849.json"])
need(report["compiler"]==version and report["baseline"]==pins["upstream"],"environment")
need(report["source_archive_sha256"]==digest(packet(name)),"compiled source identity")
need(report.get("verified") is True and report["pure_only"] is False,"incomplete replay")
order=[m["name"] for m in report["modules"]]
need([n+".lean" for n in order]==list(sources),"source order")
observed={}
source_logs={}
for item in report["modules"]:
    n=item["name"]
    need(item["exit"]==0 and digest(sources[n+".lean"])==item["source_sha256"],n)
    need(re.fullmatch("[0-9a-f]{64}",item["olean_sha256"]),n)
    need(Path(item["command"][0]).name=="lean" and item["command"][1:]==[
        "-j1","-DElab.async=false","-DwarningAsError=true","-o",n+".olean",n+".lean"],n)
    output=raw["receipts/"+n+".log"]
    source_logs[n]=digest(output)
    text=output.decode()
    need(not any(x in text for x in ["sorryAx","error:","warning:"]),n)
    for decl,used in re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S):
        axioms=sorted({t.strip() for t in used.split(",") if t.strip()})
        need(set(axioms)<=allowed and observed.get(decl,axioms)==axioms,decl)
        observed[decl]=axioms
need(observed==report["axioms"],"named audits differ from raw logs")
required={"WitegRow5849.root_excluded","WitegUpper5849.excludes","WitegHiddenSum.hidden_mass",
          "WitegEliminated5849.excludes","WitegRegisteredStart.initial_state",
          "WitegRegisteredBalance.from_registered","WitegRegisteredLive.initial",
          "WitegRegistered5849.excludes","WitegRegistered5849.registered_case"}
need(required<=observed.keys(),"missing named audit")
proof=observed["WitegRegistered5849.registered_case"]
need(set(proof)==allowed,"unexpected final axiom set")
commands=json.loads(raw["kernel-tail/commands.json"])
need([c["module"] for c in commands]==order[-12:],"kernel order")
for c in commands:
    n=c["module"]
    need(c["exit"]==0 and c["command"]==["leanchecker","-v",n],n)
    for k in ("stdout","stderr"):
        stream=raw["kernel-tail/"+n+"."+k]
        need(digest(stream)==c[k+"_sha256"],(n,k))
    need(raw["kernel-tail/"+n+".stdout"].decode().splitlines()==["replaying "+n],n)
result=json.loads(raw["kernel-tail/accepted.json"])
need(result["accepted"] is True and result["candidate_commit"]==head and
     result["kernel_modules"]==order[-12:] and result["receipt_sha256"]==digest(raw["receipts/registered-5849.json"]) and
     result["required_axioms"]=={k:observed[k] for k in required},"final marker")
summary={"run":48458852044,"job":148853804360,"artifact":meta["id"],"sha256":digest(data),
         "bytes":len(data),"zip_file_count":len(raw),"pins":pins,"compiler":version,
         "unchanged_sources":303,"local_and_hosted_sources_matched":305,"strict_compile_exits_zero":305,
         "separate_kernel_replays":12,"checked_kernel_stream_hashes":24,
         "audits_reparsed_from_logs":len(observed),"required":result["required_axioms"],
         "scope":"Single-base specialization w=5849 only; no full H3 or root result.",
         "object_hash_limit":"Runner rehashed the 305 native objects. Those objects are not part of this ZIP."}
save("validation.json",summary)
save("compiler-log-hashes.json",source_logs)
for path in ("kernel-tail/accepted.json","kernel-tail/commands.json","receipts/registered-5849.json",
             "derived-packet/source-bindings-ccd4.json"):
    (out/Path(path).name).write_bytes(raw[path])
print(json.dumps(summary))
