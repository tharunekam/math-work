#!/usr/bin/env python3
"""Independent read-only review of completed native foundation receipts."""
import datetime,hashlib,json,pathlib,re,subprocess
ROOT=pathlib.Path("/workspace/scratch/be1be249ffd4/mw-e107")
WORK=ROOT.parent
OUT=ROOT/"verification/e107-reduced-9538/session-3823/independent"
R=ROOT/"verification/e107-reduced-9538/session-3823/residual"
BASE=WORK/"runtime/e107-3823/base"
SDK=WORK/"runtime/elan/toolchains/leanprover--lean4---v4.33.1"
PIN="2c5ca191a5326ece13f334c262bce79f8d816863"
PREFIX="verification/e107-reduced-9538/session-b95b/numeric/"
SPLIT=PREFIX+"canonical-chunks-proposal/separate/"
NAMES=["ChunkCore"]+[f"Block{i}" for i in range(49)]+["Symbolic","Bridge","BoundCore","CopyCore","E107MaskCutA639"]
PATHS={m:SPLIT+m+".lean" for m in NAMES[:-3]}
PATHS.update({"BoundCore":PREFIX+"bound-case10/BoundCore.lean","CopyCore":PREFIX+"copy-batch/CopyCore.lean","E107MaskCutA639":"lemmas/E107MaskCutA639.lean"})
def sha(b):return hashlib.sha256(b).hexdigest()
def meta(p):
    b=p.read_bytes()
    return {"path":str(p.relative_to(ROOT)) if p.is_relative_to(ROOT) else str(p),"bytes":len(b),"sha256":sha(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
complete=R/"base-complete.json";cm=meta(complete)
assert cm["sha256"]=="ed0f72ccbb337c475fd1510957e835b4e392da5ccc1f2b7de9b701d65c94762b"
done=json.loads(complete.read_bytes())
assert done["status"]=="PASS" and done["modules"]==NAMES and done["base"]==str(BASE)
prov=done["provenance"]
assert prov["source_commit"]==PIN
assert prov["compiler_version"]=="Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
for label in ["compiler","kernel_checker","driver","batch_manifest"]:
    item=prov[label];p=pathlib.Path(item["path"]);m=meta(p)
    assert all(m[k]==item[k] for k in ["bytes","sha256"]),label
def command_check(module,d,phase):
    assert d["phase"]==phase and d["exit"]==0 and not d.get("timed_out",False) and d["no_error_diagnostic"]
    assert d["cwd"]==str(BASE)
    assert d["environment"]=={"PATH_prefix":str(SDK/"bin"),"LEAN_PATH":str(BASE),"LEAN_SRC_PATH":str(BASE)}
    streams=[]
    for x in ["stdout","stderr","resources"]:
        item=d[x];p=pathlib.Path(item["path"]);m=meta(p)
        assert all(m[k]==item[k] for k in ["bytes","sha256"]),(module,phase,x)
        streams.append(m)
    text=pathlib.Path(d["stdout"]["path"]).read_text()+pathlib.Path(d["stderr"]["path"]).read_text()
    assert not re.search(r"(^|\n).*\b(?:error|warning):",text)
    resource=json.loads(pathlib.Path(d["resources"]["path"]).read_bytes())
    assert resource["observer"]=="os.wait4 direct child resource usage" and d["max_rss_kib"]==resource["max_rss_kib"]
    if phase=="compile":
        assert d["command"]==[str(SDK/"bin/lean"),"-DwarningAsError=true","-R",str(BASE),"-o",module+".olean",module+".lean"]
    elif phase=="kernel":
        assert d["command"]==[str(SDK/"bin/leanchecker"),"-v",module]
    return {"phase":phase,"exit":0,"started_utc":d["started_utc"],"finished_utc":d["finished_utc"],"elapsed_seconds":d["elapsed_seconds"],"max_rss_kib":d["max_rss_kib"],"streams":streams}
results=[]
for module in NAMES:
    p=R/"modules"/(module+".json");d=json.loads(p.read_bytes())
    assert d["status"]=="PASS" and d["module"]==module and len(d["commands"])==2
    info=d["source"]
    assert info["source_commit"]==PIN and info["repository_path"]==PATHS[module]
    src=BASE/(module+".lean");sm=meta(src)
    b=subprocess.check_output(["git","show",PIN+":"+PATHS[module]],cwd=ROOT)
    assert src.read_bytes()==b
    assert all(sm[k]==info[k] for k in ["bytes","sha256","git_blob"])
    obj=BASE/(module+".olean");om=meta(obj)
    assert all(om[k]==d["object"][k] for k in ["bytes","sha256"])
    phases=[command_check(module,x,phase) for x,phase in zip(d["commands"],["compile","kernel"])]
    for phase,raw in zip(["compile","kernel"],d["commands"]):
        assert json.loads((R/"commands"/(module+"."+phase+".json")).read_bytes())==raw
    results.append({"module":module,"status":"PASS_OBSERVED_RECEIPTS_AND_CURRENT_BINDINGS","source_repository_path":PATHS[module],"source":sm,"object":om,"receipt":meta(p),"commands":phases})
named=[f"OMA.E107CompactProof.b{i}" for i in range(49)]+["OMA.E107CompactProof.allBlocks","OMA.E107CompactProof.packedRows_eq","E107Optimized.LazyResolution.valid_of_reader_case","E107Copy91.certified","E107MaskCutA639.combine_holds","E107MaskCutA639.start","E107MaskCutA639.extend","E107MaskCutA639.finalize"]
assert len(named)==57
ap=R/"commands/E107MaskCutA639.axioms.json";ad=json.loads(ap.read_bytes());axphase=command_check("E107MaskCutA639",ad,"axioms")
assert ad["command"]==[str(SDK/"bin/lean"),"-DwarningAsError=true","-R",str(BASE),"Audit3823E107MaskCutA639.lean"]
audit=BASE/"Audit3823E107MaskCutA639.lean"
expected="import E107MaskCutA639\n\n"+"".join("#print axioms "+n+"\n" for n in named)
assert audit.read_text()==expected
assert all(meta(audit)[k]==ad["audit_source"][k] for k in ["bytes","sha256"])
txt=pathlib.Path(ad["stdout"]["path"]).read_text();actual={}
for n,raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",txt):
    assert n not in actual;actual[n]=[x.strip() for x in raw.split(",") if x.strip()]
for n in re.findall(r"'([^']+)' does not depend on any axioms",txt):
    assert n not in actual;actual[n]=[]
assert set(actual)==set(named) and actual==ad["named_axioms"]
assert all(set(xs)<={"propext","Classical.choice","Quot.sound"} for xs in actual.values())
assert meta(complete)==cm
report={"schema":"e107-foundation-final-independent-review-v1","session":"sess-20261211-2010-3823","reviewer":"audit_prs","reviewed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"status":"PASS","source_commit":PIN,"base_complete":cm,"provenance":meta(R/"provenance.json"),"driver":meta(R/"verify.py"),"counts":{"modules":55,"strict_compile_commands":55,"separate_kernel_commands":55,"additional_axiom_audit_commands":1,"named_axiom_reports":57},"modules":results,"final_axiom_audit":{"receipt":meta(ap),"source":meta(audit),"command":axphase,"reports":actual},"assertions":["All55 staged source bytes, byte counts, SHA256 and Git blob identities equal the immutable pinned repository objects.","Every module has strict compiler exit0 and a separate kernel-checker exit0, with its actual saved object SHA256 still matching the receipt.","Every recorded stdout, stderr and per-child resource stream exists and matches its byte count and SHA256; no error or warning diagnostic or timeout is counted as passing.","The final audit source contains exactly the57 requested declarations and actual Lean output reports each uniquely with only allowed standard axioms.","All compiler/kernel/driver/manifest fingerprints bound by the completed provenance match the current files.","The reviewed base-complete receipt remained unchanged through the audit."],"scope_limits":["This closes the numerical foundation verification only. Residual808-bank compilation, the182-case complement, and the conditional semantic adapter remain separate obligations.","This is a native finite research receipt, not a registered H2 stock verdict, canonical merge or publication.","No Lean or kernel process was launched by this independent reviewer.","Original source authors and da78's distinct support146 receipt-authentication ownership are preserved."]}
p=OUT/"foundation-final-review-20261211.json";p.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps(meta(p),indent=2))
print(json.dumps({"counts":report["counts"],"source_bytes":sum(x["source"]["bytes"] for x in results),"object_bytes":sum(x["object"]["bytes"] for x in results)}))

