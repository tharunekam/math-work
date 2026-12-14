#!/usr/bin/env python3
"""Read-only independent audit of the two original Qx4d proof jobs.
No Lean invocation, proof edit, network access, or acceptance shortcut.
"""
import base64, collections, json, pathlib, re, sys
from decode import ROOT, recover, sha, blob, jloads, strip_stamp
METADATA=jloads((ROOT/"metadata.json").read_bytes())
EXPECTED=jloads((ROOT/"expected.json").read_bytes())
ALLOWED={"propext","Classical.choice","Quot.sound"}
RELEASE="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
COMPILER="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RUNTIME="40753b6db32d519395371b13ef4f79db1fa82dad3ec6a11258c399e182511413"
BINARIES={"bin/lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550","bin/leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
VERIFIER="d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
def norm(s):return re.sub(r"\s+","",s)
def strip_comments(s):
    out=[];i=0;level=0
    while i<len(s):
        if s[i:i+2]=="/-":level+=1;i+=2
        elif level and s[i:i+2]=="-/":level-=1;i+=2
        elif level:i+=1
        elif s[i:i+2]=="--":
            j=s.find("\n",i);i=len(s) if j<0 else j
        else:out.append(s[i]);i+=1
    assert level==0
    return "".join(out)
def audit(row):
    checks=[]
    def ck(name,value):
        checks.append({"check":name,"pass":bool(value)})
        if not value:raise AssertionError(f"row{row}: {name}")
    rowmeta=next(x for x in METADATA["rows"] if x["row"]==row)
    claim=next(x for x in METADATA["claim"]["rows"] if x["row"]==row)
    base,index=claim["base"],claim["original_index"]
    run=rowmeta["run"];jobs=rowmeta["jobs"]["jobs"]
    ck("actual terminal original run",run["id"]==claim["run_id"] and run["head_sha"]==claim["activation_commit"] and run["run_attempt"]==1 and run["status"]=="completed" and run["conclusion"]=="success")
    ck("actual original workflow",run["path"]==f".github/workflows/e1052-row{row}-qx4d.yml")
    ck("actual terminal original job",len(jobs)==1 and jobs[0]["id"]==claim["job_id"] and jobs[0]["status"]=="completed" and jobs[0]["conclusion"]=="success")
    stages=recover(row);decoded={};bindings={}
    for stage,e in stages.items():
        p=e["payload"];h=e["header"];out={};pins=[]
        ck(f"{stage} payload identity",p["schema"]==f"e1052-row{row}-complete-text-export-v1" and p["session"]=="sess-20261214-0559-qx4d" and p["stage"]==stage and p["native_acceptance_inferred"] is False)
        ck(f"{stage} exact member counts",len(p["files"])==h["files"] and len(p["binary_artifact_entries"])==h["binary_entries"])
        for f in p["files"]:
            path=f["path"];b=base64.b64decode(f["base64"],validate=True)
            ck(f"{stage} safe unique path {path}",path not in out and not path.startswith("/") and ".." not in pathlib.PurePosixPath(path).parts)
            ck(f"{stage} payload hash {path}",len(b)==f["bytes"] and sha(b)==f["sha256"])
            ck(f"{stage} exact UTF8 {path}",b.decode("utf-8").encode("utf-8")==b)
            out[path]=b;pins.append({"path":path,"bytes":len(b),"sha256":sha(b),"git_blob":blob(b)})
        ck(f"{stage} unique binary paths",len({x["path"] for x in p["binary_artifact_entries"]})==len(p["binary_artifact_entries"]))
        decoded[stage]=out;bindings[stage]=pins
    f=decoded["complete"];prepared=decoded["prepared"]
    def js(path):return jloads(f[path])
    def tx(path):return f[path].decode("utf-8")
    def bind(label,b,pin):
        ck(label+" bytes/hash",len(b)==pin["bytes"] and sha(b)==pin["sha256"])
        if "git_blob" in pin:ck(label+" Git blob",blob(b)==pin["git_blob"])
    for path,b in prepared.items():
        if path!="SHA256SUMS":ck("prepared-to-complete unchanged "+path,path in f and f[path]==b)
    req=js("setup/request.json");prep=js("prepare-result.json");prove=js("prove-result.json")
    request_path=f"verification/erdos1052/session-qx4d/row{row}/request.json"
    expected_request_sha={682:"028b3aea5ccee92bb541061a83ce55286f304fbb67d798c95625ae814c2999a3",701:"4625c181bd8aeb230838b9351d7e39e89bf52a5b3ee29aebd9a4c4231382f6ae"}[row]
    ck("independently pinned activation request",sha(f["setup/request.json"])==expected_request_sha and f["setup/request.json"]==f["provenance/"+request_path])
    control_base=f"verification/erdos1052/session-qx4d/row{row}/"
    expected_controls={f".github/workflows/e1052-row{row}-qx4d.yml"}|{control_base+x for x in ["check.py","export.py",f"generation/GenerateRow{row}.lean","generation/generate_modules.py","setup_runtime.py","verify.py"]}
    ck("exact frozen control key set",set(req["control_blobs"])==expected_controls and set(prep["controls"])==set(prove["controls"])==expected_controls|{request_path})
    manifest=js("proof/source-manifest.json");receipt=js("proof/result.json")
    sourcebase="prepared/source/";project="proof/project/"
    generated=js(sourcebase+f"row{row}-generated-manifest.json")
    data=js(sourcebase+f"row{row}-cursors.json");n=generated["segments"]
    ck("real bounded segment count",type(n) is int and 0<n<=32 and n==len(data["cursors"])-1)
    ck("original resources unchanged",req["resources"]=={"command_seconds":300,"compiler_threads":1,"encoded_actions":704 if row==682 else 794,"maximum_segments":32,"memory_mib":3500,"segment_fuel":32})
    ck("proof receipt genuine pass",receipt["status"]=="passed" and receipt["stock_checker_verdict"] is None and receipt["upstream_publication"] is None)
    ck("proof receipt exact counts",receipt["commands_total"]==receipt["commands_passed"]==2*n+15 and len(receipt["axiom_reports"])==n+23 and len(receipt["objects"])==n+7)
    ck("proof receipt original strict limits",receipt["memory_mib"]==3500 and receipt["compile_seconds"]==receipt["kernel_seconds"]==300 and receipt["runner_sha256"]==VERIFIER)
    ck("proof outcome guarded",prove["status"]=="proved" and prove["native_row_proved"] is True and prove["commands_passed"]==2*n+15 and prove["axiom_reports"]==n+23 and prove["canonical_entrypoint"]["function"]=="main")
    ck("preparation never asserted proof",prep["status"]=="prepared" and prep["native_row_proved"] is False and prep["proof_acceptance"] is False)
    for label,stage in [("prepare",prep),("prove",prove)]:
        ck(label+" original identity",stage["packet"]==row and stage["width"]==base and stage["original_position"]==index and stage["exponent"]==53 and stage["mode"]=="ordinary" and stage["head"]==claim["activation_commit"] and stage["run_id"]==str(claim["run_id"]) and stage["run_attempt"]=="1")
        ck(label+" exact original source pin",stage["original_source_commit"]==claim["original_source_commit"] and stage["source_control_git_rechecks"]=="passed")
        ck(label+" observed counts",stage["actual_segments"]==n and stage["source_modules"]==n+6)
        ck(label+" no inflated conclusion",stage["official_stock_accepted"] is False and stage["root_problem_proved"] is False and stage["publication_performed"] is False)
    ck("historical generation provenance",manifest["source_commit"] is None and receipt["source_commit"] is None and manifest["generated_by_control_commit"]==claim["activation_commit"] and manifest["claim_commit"]==req["source_commit"]==receipt["claim_commit"])
    ck("manifest unchanged",f["prepared/source-manifest.json"]==f["proof/source-manifest.json"] and sha(f["proof/source-manifest.json"])==receipt["source_manifest_sha256"]==prep["source_manifest_sha256"])
    bind("actual proof receipt",f["proof/result.json"],prove["proof_receipt"])
    ck("frozen controls agree",prep["controls"]==prove["controls"])
    for path,pin in prove["controls"].items():
        bind("frozen control "+path,f["provenance/"+path],pin)
        if path in req["control_blobs"]:ck("requested frozen Git blob "+path,pin["git_blob"]==req["control_blobs"][path])
    bind("frozen verifier",f[f"provenance/verification/erdos1052/session-qx4d/row{row}/verify.py"],req["verifier"])
    ck("exact accepted verifier",req["verifier"]["sha256"]==VERIFIER and req["verifier"]["git_blob"]=="c9f4217694fffe739d449530ba513a704cc8c6be")
    contract=f"Row{row}Contract.lean"
    bind("independent contract",f[sourcebase+contract],req["contract"])
    ck("independent contract unchanged",f[sourcebase+contract]==f[project+contract]==f["provenance/independent/"+contract])
    ck("exact original inputs",manifest["inputs"]==[dict(path=f"original/CellOrdinary{base}.lean",bytes=claim["original_bytes"],git_blob=claim["original_blob"],sha256=claim["original_sha256"])])
    original=rowmeta["original"]["content"].encode()
    bind("independently fetched immutable original",original,{"bytes":claim["original_bytes"],"git_blob":claim["original_blob"],"sha256":claim["original_sha256"]})
    ck("original source unchanged in both roots",f[sourcebase+f"original/CellOrdinary{base}.lean"]==f[project+f"original/CellOrdinary{base}.lean"]==original)
    for pin in req["inputs"]:bind("input "+pin["path"],f[sourcebase+pin["path"]],pin)
    for pin in EXPECTED["dependency_pins"]:
        bind("known dependency "+pin["path"],f[sourcebase+pin["path"]],pin)
    runtime=js("proof/runtime-manifest.json")
    ck("runtime manifest exact copies",f["proof/runtime-manifest.json"]==f["prepared/runtime-manifest.json"]==f["setup/runtime-manifest.json"] and sha(f["proof/runtime-manifest.json"])==RUNTIME==receipt["runtime_manifest_sha256"])
    ck("official runtime identity",runtime["compiler_commit"]==COMPILER and runtime["release_sha256"]==RELEASE and runtime["toolchain"]=="leanprover/lean4:v4.33.1")
    ck("selected official runtime inventory",len(runtime["files"])==3822 and len({x["path"] for x in runtime["files"]})==3822 and sum(x["bytes"] for x in runtime["files"] if x["kind"]=="file")==801310301)
    for path,h in BINARIES.items():ck("official binary "+path,next(x for x in runtime["files"] if x["path"]==path)["sha256"]==h)
    runtime_summaries=[prep["runtime"],prep["runtime_after"],prove["runtime"],prove["runtime_after"],receipt["runtime_before"],receipt["runtime_after"]]
    for i,r in enumerate(runtime_summaries):
        ck("runtime before/after "+str(i),r["status"]=="passed" and r["binary_sha256"]==BINARIES and r["compiler_commit"]==COMPILER and r["release_sha256"]==RELEASE and r["toolchain"]==runtime["toolchain"] and r["files_and_symlinks"]==3822 and r["regular_file_bytes"]==801310301)
    install=js("setup/runtime-install.json")
    ck("actual authenticated SDK extraction",install["status"]=="passed" and install["archive_authenticated"] is True and install["archive_bytes"]==install["expected_bytes"]==570405234 and install["archive_sha256"]==install["expected_sha256"]==RELEASE and install["runtime_manifest_sha256"]==RUNTIME and install["runtime_files_and_symlinks"]==3822 and install["selected_members"]==3916 and install["proof_executed"] is False)
    sources=manifest["sources"];modprefix=f"lemmas.E1052SessionQx4d.Row{row}"
    expected_modules=[x["module"] for x in EXPECTED["dependency_pins"]]+[modprefix+".Cursors"]+[modprefix+f".Segment{i:02d}" for i in range(n)]+[modprefix+".Final",f"Row{row}Contract"]
    ck("complete source module order",[s["module"] for s in sources]==expected_modules)
    expected_objects={mod.replace(".","/")+".olean" for mod in expected_modules+["VerificationAxiomAudit"]}
    ck("all unique expected native object paths",len(receipt["objects"])==len(expected_objects) and {x["path"] for x in receipt["objects"]}==expected_objects)
    expected_binary_paths={"proof/project/"+p for p in expected_objects}|{"prepared/source/"+x["path"].replace(".lean",".olean") for x in EXPECTED["dependency_pins"]}
    ck("exact complete binary inventory paths",{x["path"] for x in stages["complete"]["payload"]["binary_artifact_entries"]}==expected_binary_paths)
    for pin in sources:
        bind("frozen source "+pin["path"],f[sourcebase+pin["path"]],pin)
        ck("compiled source exact "+pin["path"],f[sourcebase+pin["path"]]==f[project+pin["path"]])
        ck("no compiler proof shortcut "+pin["path"],re.search(r"\b(ofReduceBool|skipKernelTC)\b",strip_comments(tx(project+pin["path"]))) is None)
    ck("before/after source identity",receipt["sources_before"]==receipt["sources_after"]==receipt["snapshot_sources_after"])
    expected_source_paths=[x["path"] for x in sources]+[x["path"] for x in manifest["inputs"]]
    ck("full source audit coverage",[x["path"] for x in receipt["sources_before"]]==expected_source_paths)
    for pin in receipt["sources_before"]:
        bind("actual audited source "+pin["path"],f[sourcebase+pin["path"]],pin)
        if pin["path"] in {x["path"] for x in sources}:
            ck("strict source audit "+pin["path"],pin["source_audit"]["disallowed_tokens"]==[] and pin["source_audit"]["strict_options_preserved"] is True)
    auditpin=receipt["axiom_audit_source"];bind("synthetic audit source",f[project+auditpin["path"]],auditpin)
    targets=EXPECTED["core_targets"]+[f"E1052SessionQx4d.Row{row}.initial",f"E1052SessionQx4d.Row{row}.cutoff_exact"]+[f"E1052SessionQx4d.Row{row}.segment{i:02d}" for i in range(n)]+[f"E1052SessionQx4d.Row{row}."+name for name in ["residual_closed","position","accepted","closed"]]+[f"E1052SessionQx4d.Row{row}Review."+name for name in ["position_exact","accepted_exact","closed_exact"]]
    ck("exact complete axiom targets",targets==manifest["axiom_targets"] and len(targets)==n+23)
    audit_text=tx(project+auditpin["path"])
    ck("exact raw axiom source requests",re.findall(r"^#print axioms (.+)$",audit_text,re.M)==targets)
    commands=js("proof/commands.json");gencommands=js("generation/commands.json");sdk=f"/home/runner/work/_temp/row{row}-sdk"
    ck("full command count",len(commands)==2*n+15)
    ck("five untrusted generation commands",len(gencommands)==5 and [c["label"] for c in gencommands]==["prepare-PureNumericDefault","prepare-lemmas.H3ResidualF2f3.Composition","prepare-lemmas.H3SegmentedF2f3.Adapter","untrusted-full-cursor-generation","emit-literal-proof-obligations"])
    expected_cmds=[("compiler-version",[sdk+"/bin/lean","--version"],30)]
    for mod in expected_modules+["VerificationAxiomAudit"]:
        path=mod.replace(".","/");label="axiom-audit" if mod=="VerificationAxiomAudit" else mod
        expected_cmds += [("compile-"+label,[sdk+"/bin/lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500","-o",path+".olean",path+".lean"],300),("kernel-"+label,[sdk+"/bin/leanchecker","--verbose",mod],300)]
    sample_count=0;peaks=[];wall=[]
    for prefix,cmds in [("generation",gencommands),("proof",commands)]:
        for i,c in enumerate(cmds):
            ck(f"{prefix} successful command {i}",c["index"]==i and c["status"]=="passed" and c["exit_code"]==0 and c["failure_reason"] is None and c["elapsed_seconds"]<c["timeout_seconds"] and c["rss_limit_mib"]==3500 and c["peak_sampled_group_rss_bytes"]<=3500*1048576)
            if prefix=="proof":
                label,argv,timeout=expected_cmds[i]
                ck(f"exact command {i}",c["label"]==label and c["argv"]==argv and c["timeout_seconds"]==timeout and c["cwd"]=="/home/runner/work/_temp/result/proof/project")
                ck(f"clean command environment {i}",c["environment"]=={"LANG":"C.UTF-8","LC_ALL":"C.UTF-8","LEAN_PATH":c["cwd"],"PATH":sdk+"/bin:/usr/bin:/bin","TMPDIR":"/home/runner/work/_temp/result/proof/tmp"})
            for stream in ["stdout","stderr","resources"]:bind(f"{prefix} command {i} {stream}",f[prefix+"/"+c[stream]["path"]],c[stream])
            ck(f"{prefix} no stderr {i}",not f[prefix+"/"+c["stderr"]["path"]])
            samples=[jloads(line) for line in tx(prefix+"/"+c["resources"]["path"]).splitlines() if line]
            ck(f"{prefix} resource sample peak {i}",len(samples)>0 and max(s["rss_bytes"] for s in samples)==c["peak_sampled_group_rss_bytes"] and all(s["rss_bytes"]>=0 and s["elapsed_seconds"]>=0 for s in samples))
            if prefix=="proof":
                sample_count+=len(samples);peaks.append(c["peak_sampled_group_rss_bytes"]);wall.append(c["elapsed_seconds"])
                if c["label"].startswith("kernel-"):ck(f"native kernel transcript {i}",tx(prefix+"/"+c["stdout"]["path"]).strip()=="replaying "+c["argv"][-1])
                elif c["label"].startswith("compile-") and c["label"]!="compile-axiom-audit":ck(f"clean compiler stdout {i}",not f[prefix+"/"+c["stdout"]["path"]])
    ck("version stdout exact",tx("proof/"+commands[0]["stdout"]["path"]).strip()==receipt["compiler_version"] and COMPILER in receipt["compiler_version"] and "4.33.1" in receipt["compiler_version"])
    axout=tx("proof/"+commands[-2]["stdout"]["path"]);reports=[]
    for line in axout.splitlines():
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
        no=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
        ck("raw named axiom output syntax",m is not None or no is not None)
        name=m[1] if m else no[1];axioms=[x.strip() for x in m[2].split(",") if x.strip()] if m else []
        ck("raw named permitted axioms "+name,set(axioms)<=ALLOWED)
        reports.append({"declaration":name,"axioms":axioms})
    ck("raw reports exactly match receipt",reports==receipt["axiom_reports"] and [x["declaration"] for x in reports]==targets)
    native_index={x["path"]:x for x in stages["complete"]["payload"]["binary_artifact_entries"]}
    ck("complete native inventory size",len(native_index)==n+10)
    for obj in receipt["objects"]:
        ent=native_index["proof/project/"+obj["path"]]
        ck("native object inventory "+obj["path"],obj["bytes"]==ent["bytes"] and obj["sha256"]==ent["sha256"])
    original_text=original.decode();packed_literal=re.search(r"ordinaryCells\[\d+\]\? = some (0x[0-9a-f]+)",original_text)[1];packed=int(packed_literal,16)
    word=packed>>7;digits=[]
    while word:
        if word&1:digits.append(8);word>>=1
        else:digits.append(1 if word&2 else 0);word>>=2
    code=sum(d*9**i for i,d in enumerate(digits));cutoff=1<<(packed%128)
    ck("unmodified original packet data",data["row"]==row and data["w"]==base and data["e"]==53 and data["mode"]=="ordinary" and data["position"]==index and data["packed"]==packed and data["cutoff"]==cutoff and data["actions"]==len(digits) and data["chunk_fuel"]==32 and data["complete"] is True)
    ck("generated metadata exact",generated["session_id"]=="sess-20261214-0559-qx4d" and generated["original_manifest_index"]==row and generated["original_position"]==index and generated["original_source_sha256"]==sha(original) and generated["encoded_actions"]==len(digits) and generated["segment_fuel"]==32 and generated["tail_actions_not_inferred_from_code_length"] is True and generated["terminal_cursor"]==[[],0] and generated["action_counts"]=={str(k):digits.count(k) for k in [0,1,8]})
    cursors=data["cursors"];ck("initial complete cursor",cursors[0]==[[[55,{"lower":2048,"tags":[31,223,607],"ratio":[1,1]}]],code])
    ck("terminal complete cursor",cursors[-1]==[[],0] and all(c!=[[],0] for c in cursors[:-1]))
    ck("all pending counts",[len(c[0]) for c in cursors]==generated["pending_counts"])
    prefix=f"lemmas/E1052SessionQx4d/Row{row}/";curtext=tx(sourcebase+prefix+"Cursors.lean")
    defs=re.findall(r"def cursor(\d+) : Cursor :=\s*(.*?)(?=\n(?:def cursor|theorem |def rowResidual|end )|\Z)",curtext,re.S)
    ck("all literal cursor definitions",len(defs)==n+1 and [int(x[0]) for x in defs]==list(range(n+1)))
    natural_fields=0;some_states=0;none_states=0;tags_count=0
    def nat(v,name):
        nonlocal natural_fields
        ck(name,type(v) is int and v>=0);natural_fields+=1;return str(v)
    for i,(pending,remain) in enumerate(cursors):
        items=[]
        for j,(depth,state) in enumerate(pending):
            ds=nat(depth,f"cursor{i} pending{j} depth")
            if state is None:none_states+=1;st="none"
            else:
                some_states+=1;ck(f"cursor{i} pending{j} state fields",set(state)=={"lower","tags","ratio"} and len(state["ratio"])==2)
                low=nat(state["lower"],f"cursor{i} pending{j} lower")
                ts=[nat(t,f"cursor{i} pending{j} tag{k}") for k,t in enumerate(state["tags"])];tags_count+=len(ts)
                rn=nat(state["ratio"][0],f"cursor{i} pending{j} numerator");rd=nat(state["ratio"][1],f"cursor{i} pending{j} denominator")
                st=f"some ⟨{low}, [{', '.join(ts)}], ⟨{rn}, {rd}⟩⟩"
            items.append(f"({ds}, {st})")
        rem=nat(remain,f"cursor{i} remaining code")
        literal=f"([{', '.join(items)}], {rem})"
        ck(f"cursor{i} complete literal equality",norm(defs[i][1])==norm(literal))
        ck(f"cursor{i} exact original code suffix",remain==code//(9**(32*i)))
    def signature(text,name):
        m=re.search(r"\btheorem\s+"+re.escape(name)+r"\s*:\s*(.*?)\s*:=",text,re.S)
        assert m is not None,name
        return norm(m[1])
    final=tx(sourcebase+prefix+"Final.lean");contract_text=tx(sourcebase+contract)
    for name in ["position","accepted","closed"]:
        ck("exact original signature "+name,signature(final,name)==signature(original_text,name))
        sig=signature(contract_text,name+"_exact").replace("WitegRejectedCover.","").replace("WitegNumericInstructions.","").replace("WitegForest.Mode.ordinary",".ordinary").replace("WitegForest.","")
        ck("independent literal contract "+name,sig==signature(original_text,name))
        ck("independent endpoint used "+name,f"E1052SessionQx4d.Row{row}.{name}" in contract_text)
    ck("initial theorem literal",norm(signature(curtext,"initial"))==norm(f"cursor00 = ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)], WitegNumericInstructions.expand ({packed_literal} >>> 7))"))
    ck("cutoff theorem literal",signature(curtext,"cutoff_exact")==norm(f"2 ^ ({packed_literal} % 128) = {cutoff}"))
    residual=f"def rowResidual (c : Cursor) : Option Nat := residual WitegSingleExceptions.filter (WitegRawTerminals.valueAt (makeConfig {base} 53 .ordinary).tailCap (WitegDyadicFast.fastTable {base} 53 {cutoff})) (makeConfig {base} 53 .ordinary) c.1 c.2"
    ck("exact original residual evaluator",norm(residual) in norm(curtext))
    for i in range(n):
        st=tx(sourcebase+prefix+f"Segment{i:02d}.lean")
        ck(f"segment{i} literal transition",signature(st,f"segment{i:02d}")==norm(f"checkSegment WitegSingleExceptions.filter {base} 53 .ordinary {cutoff} 32 cursor{i:02d} cursor{i+1:02d} = true"))
        ck(f"segment{i} kernel decision","= true := by decide +kernel" in st)
        bridge=f"checkSegment_preserves_residual WitegSingleExceptions.filter {base} 53 .ordinary {cutoff} 32 cursor{i:02d} cursor{i+1:02d} segment{i:02d}"
        ck(f"segment{i} full residual chain",norm(bridge) in norm(final))
    ck("all segment imports",re.findall(r"^import (.+)$",final,re.M)==[modprefix+f".Segment{i:02d}" for i in range(n)])
    accepted=final[final.index("theorem accepted"):final.index("theorem closed")]
    ck("all original four acceptance guards",accepted.count("· decide +kernel")==4 and norm(f"apply test_of_residual .ordinary {base} {packed_literal}") in norm(accepted) and norm("· rw [cutoff_exact] have h := residual_closed rw [initial] at h exact h") in norm(accepted))
    ck("original final bridge",norm("single _ _ _ accepted") in norm(final) and "_ = some 0 := rfl" in final)
    source_bindings=[]
    for pin in generated["files"]:
        b=f[sourcebase+pin["path"]]
        ck("generated row source manifest "+pin["path"],pin["path"].startswith(prefix) and sha(b)==pin["sha256"])
        cleaned=strip_comments(b.decode())
        ck("no proof escape tokens "+pin["path"],re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b",cleaned) is None)
        source_bindings.append({"path":pin["path"],"bytes":len(b),"sha256":sha(b),"git_blob":blob(b)})
    ck("generated exact file set",{x["path"] for x in generated["files"]}=={prefix+"Cursors.lean",prefix+"Final.lean"}|{prefix+f"Segment{i:02d}.lean" for i in range(n)})
    report={"schema_version":1,"status":"PASS_ROOT_ACTUAL_PROOF_AND_FULL_LITERAL_AUDIT","session_id":METADATA["claim"]["session_id"],"claim_commit":METADATA["claim_commit"],"original_author_session":"sess-20261214-0559-qx4d","row":row,"mode":"ordinary","base":base,"original_index":index,"exponent":53,"original_source_commit":claim["original_source_commit"],"original_source_blob":claim["original_blob"],"activation_commit":claim["activation_commit"],"run_id":claim["run_id"],"job_id":claim["job_id"],"source_commit_at_execution":None,"runtime_manifest_sha256":RUNTIME,"runtime_files_and_symlinks":3822,"runtime_regular_file_bytes":801310301,"segments":n,"full_cursors":n+1,"encoded_actions":len(digits),"encoded_count_is_not_terminal_step_count":True,"zero_code_nonterminal_checkpoints":[i for i,c in enumerate(cursors) if c[1]==0 and c[0]],"some_states":some_states,"none_states":none_states,"ordered_tag_entries":tags_count,"natural_fields":natural_fields,"source_modules":len(sources),"row_source_files":len(source_bindings),"row_source_bytes":sum(x["bytes"] for x in source_bindings),"proof_commands":len(commands),"generation_commands":len(gencommands),"strict_compilations":len(sources)+1,"native_module_replays":len(sources)+1,"named_axiom_reports":len(reports),"resource_samples":sample_count,"peak_sampled_group_RSS_bytes":max(peaks),"longest_proof_command_seconds":max(wall),"receipt_bytes":len(f["proof/result.json"]),"receipt_sha256":sha(f["proof/result.json"]),"receipt_git_blob":blob(f["proof/result.json"]),"sources":source_bindings,"transport":{"stages":{s:{"files":len(decoded[s]),"binary_entries":len(stages[s]["payload"]["binary_artifact_entries"]),"parts":stages[s]["header"]["parts"],"compressed":stages[s]["header"]["compressed"],"payload":stages[s]["header"]["payload"]} for s in stages},"log_bytes":len(stages["complete"]["log_bytes"]),"log_sha256":sha(stages["complete"]["log_bytes"]),"log_git_blob":blob(stages["complete"]["log_bytes"])},"checks_passed":len(checks),"checks":checks,"scope":"Exact original finite row only. No whole-H3, root, stock checker or upstream verdict.","native_archive_limit":"Native object bytes and ZIPs were not downloaded locally in this root audit; exact indices and original replay receipts were authenticated.","runtime_limit":"Actual original installer authenticated official archive and selected SDK members; this audit checks the complete installed-runtime manifest and before/after receipts, not independent SDK byte acquisition.","no_Lean_rerun":True,"stock_checker_verdict":None}
    (ROOT/f"row{row}-root-audit.json").write_text(json.dumps(report,separators=(",",":"))+"\n")
    (ROOT/f"row{row}-root-exports.json").write_text(json.dumps(bindings,separators=(",",":"))+"\n")
    return {k:v for k,v in report.items() if k not in ["checks","sources","transport"]}
if __name__=="__main__":
    for row in [int(x) for x in sys.argv[1:]] or [682,701]:
        print(json.dumps(audit(row),separators=(",",":")))

