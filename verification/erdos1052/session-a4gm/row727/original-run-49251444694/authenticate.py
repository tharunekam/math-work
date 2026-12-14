#!/usr/bin/env python3
"""Read-only authentication of the original Row727 Actions artifact; never executes archived code."""
import argparse, hashlib, json, re, shlex, sys, time, zipfile
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
SESSION = "sess-20261214-0603-a4gm"
AUTHOR = "sess-20261214-0557-1754"
ACTIVATION = "72bb323ed92c56886748ae348e03c467c2f6319c"
TAKEOVER = "c08dbfe9c61b5f52e616e18ac32ecba919eac5d5"
GENERATION = "42ba8c49f05e34655ab3630cf9f9aa971e715255"
BASELINE = "32049b3a952a5d78df0eb3d8497e9c4c9f778a66"
ORIGINAL = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
ZIP_SHA = "dae226edcfac0a1f4115cc3bff7491e810a96afd763c9042a53c77326dab3abd"
RUN, JOB, ARTIFACT = 49251444694, 151522256000, 16734491792
ORIGINAL_SHA = "73f5882fdc1a861e24b3a4da37239656eb76e6e08dc8b187fb9e72ebf30cd088"
VERIFIER_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
RECEIPT_SHA = "01475b69e8a39219be43f73cc773d23b2d86a4f3f35094221d2ffb3c01c71e77"
FINAL_SHA = "1117d36e5f065843b696c20b5e70cb70e624b7b4dcd7aab7d765555ec8825cb7"
RELEASE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
VERSION = f"Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit {COMPILER_COMMIT}, Release)"
BINARIES = {"bin/lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550","bin/leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
CELL = "0xc6e8027a031dad756beb580009ed01fd476d758dbb7b5dadb59269bdedfd77df506f46e3edbaffbfeeac1fa93dedeb7b01b7ffdbfbffeddedfbbdbfffdff6adb768ffffbdf56d1b7b000000000600375ebdfaf7bd0001024da00375ebdfaf7bd7f5fff57fd580ebb5d5a6f5ffa003ea00ef68dfff56baefadafed1dd5afa8ddf7dbbfefb7fbf56db7aeefbd7778eef7ef7b7bfd5a031f6fb6fab5b33"
NS = "E1052Session1754.Row727"
ROWPATH = "lemmas/E1052Session1754/Row727/"
ROWMODULE = "lemmas.E1052Session1754.Row727."
COMMON = ["PureNumericDefault", "lemmas.H3ResidualF2f3.Composition", "lemmas.H3SegmentedF2f3.Adapter"]
MODULES = COMMON + [ROWMODULE+"Cursors"] + [ROWMODULE+f"Segment{i:02}" for i in range(28)] + [ROWMODULE+"Final", "review.Row727Contract"]
DEPENDENCY_TARGETS = ["H3ResidualF2f3."+s for s in ["residual_singleton","child_splice","decode_succ","advance_preserves_residual","compose_segments","decode_of_advance","decode_of_segment_and_residual","run_of_residual","run_of_advance","test_of_residual","test_of_advance"]] + ["H3SegmentedF2f3."+s for s in ["cachedAdvance_eq","checkSegment_sound","checkSegment_preserves_residual"]]
TARGETS = DEPENDENCY_TARGETS + [NS+"."+s for s in ["initial","cutoff_exact"]+[f"segment{i:02}" for i in range(28)]+["residual_closed","position","accepted","closed"]] + [NS+"Review."+s+"_exact" for s in ["position","accepted","closed"]]
ALLOWED = {"propext","Classical.choice","Quot.sound"}
def need(v,m):
    if not v: raise AssertionError(m)
def sha(b): return hashlib.sha256(b).hexdigest()
def binding(b): return {"bytes":len(b),"sha256":sha(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def read(p): need(p.is_file() and not p.is_symlink(),str(p)+" not a regular file"); return p.read_bytes()
def obj(p): return json.loads(read(p))
def match_bytes(b,spec,label):
    got=binding(b)
    for k in got:
        if k in spec: need(got[k]==spec[k],label+" "+k+" differs")
    return got
def exact_path(s):
    p=PurePosixPath(s); need(not p.is_absolute() and ".." not in p.parts and str(p)==s and "\\" not in s,"unsafe path "+s);return s
def norm(s): return " ".join(s.split())
def literal_types(s,suffix=""):
    pairs=re.findall(r"(?ms)^theorem (position|accepted|closed)"+re.escape(suffix)+r"\s*:\s*(.*?)\s*:=",s)
    need(len(pairs)==3 and len(dict(pairs))==3,"literal theorem inventory")
    return {k:norm(v) for k,v in pairs}
def code_only(text):
    out=list(text); i=0; depth=0; line=False; string=False
    while i<len(text):
        pair=text[i:i+2]; c=text[i]
        if line:
            if c=="\n": line=False
            else: out[i]=" "
        elif depth:
            if pair=="/-":out[i:i+2]="  ";depth+=1;i+=1
            elif pair=="-/":out[i:i+2]="  ";depth-=1;i+=1
            elif c!="\n":out[i]=" "
        elif string:
            if c=="\\" and i+1<len(text):out[i:i+2]="  ";i+=1
            else:
                if c=='"':string=False
                if c!="\n":out[i]=" "
        elif pair=="--":out[i:i+2]="  ";line=True;i+=1
        elif pair=="/-":out[i:i+2]="  ";depth=1;i+=1
        elif c=='"':out[i]=" ";string=True
        i+=1
    need(depth==0 and not string,"unterminated source lexical construct")
    return "".join(out)
def natural(n):
    need(type(n) is int and n>=0,"invalid exact natural");return str(n)
def cursor_literal(c):
    need(type(c) is list and len(c)==2 and type(c[0]) is list,"cursor schema")
    items=[]
    for x in c[0]:
        need(type(x) is list and len(x)==2,"item schema")
        depth,state=x
        if state is None:value="none"
        else:
            need(type(state) is dict and set(state)=={"lower","tags","ratio"} and type(state["tags"]) is list and type(state["ratio"]) is list and len(state["ratio"])==2,"full state schema")
            value="some ⟨"+natural(state["lower"])+", ["+", ".join(natural(n) for n in state["tags"])+"], ⟨"+", ".join(natural(n) for n in state["ratio"])+"⟩⟩"
        items.append("("+natural(depth)+", "+value+")")
    return "(["+",\n    ".join(items)+"], "+natural(c[1])+")"
def main(root):
    report={"session_id":SESSION,"source_author":AUTHOR,"takeover_commit":TAKEOVER,"scope":"Original Row727 only; byte/receipt authentication, no Lean rerun or generated-source changes.","started_utc":datetime.now(timezone.utc).isoformat(),"proof_executed":False,"status":"running","checks":[]}
    def checked(s):report["checks"].append(s)
    start=time.monotonic()
    try:
        archive=read(root/"original-artifact.zip")
        need(len(archive)==5900112 and sha(archive)==ZIP_SHA,"actual ZIP identity")
        extracted=root/"extracted"; e=extracted/"e1052-row727-1754/evidence"; p=e/"proof"; project=p/"project"
        inventory=obj(root/"archive-inventory.json")
        need(len(inventory)==365 and len({x["path"] for x in inventory})==365,"fixed ZIP inventory")
        with zipfile.ZipFile(root/"original-artifact.zip") as z:
            infos=z.infolist()
            need(len(infos)==365 and sum(x.file_size for x in infos)==22014901,"ZIP dimensions")
            need({x.filename for x in infos}=={x["path"] for x in inventory},"ZIP inventory set")
            for item in inventory:
                name=exact_path(item["path"]); data=z.read(name)
                need(data==read(extracted/name),"archive/extracted bytes "+name)
                match_bytes(data,item,name)
        checked("Actual ZIP digest, all365 members, full CRC reads and exact extracted bytes")
        run=obj(root/"run.json");jobs=obj(root/"jobs.json");artifact=obj(root/"artifact.json");artifacts=obj(root/"artifacts.json")
        need(run["id"]==RUN and run["head_sha"]==ACTIVATION and run["run_attempt"]==1 and run["status"]=="completed" and run["conclusion"]=="success","run identity/result")
        need(run["path"]==".github/workflows/e1052-row727-session-1754.yml" and run["head_branch"]=="swarm/problem-Erdos1052.erdos_1052","executing workflow")
        need(len(jobs["jobs"])==1,"job count");job=jobs["jobs"][0]
        need(job["id"]==JOB and job["run_id"]==RUN and job["head_sha"]==ACTIVATION and job["conclusion"]=="success" and job["status"]=="completed","job identity")
        need(all(s["status"]=="completed" and s["conclusion"]=="success" for s in job["steps"]),"job steps")
        need(artifact in artifacts["artifacts"] and len(artifacts["artifacts"])==1,"artifact list")
        need(artifact["id"]==ARTIFACT and artifact["name"]==f"e1052-row727-1754-{RUN}-1" and artifact["size_in_bytes"]==5900112 and artifact["digest"]=="sha256:"+ZIP_SHA and not artifact["expired"],"artifact metadata")
        need(artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==ACTIVATION,"artifact/run link")
        checked("Original API run/job/attempt/activation/artifact linkage")
        bindings=obj(root/"external-bindings.json")["bindings"]
        need(len(bindings)==13,"external immutable inventory")
        for spec in bindings:match_bytes(read(e/spec["dest"]),spec,"immutable "+spec["key"])
        need(sha(read(e/"controls/frozen-verify.py"))==VERIFIER_SHA and read(e/"controls/frozen-verify.py")==read(p/"verify.py"),"frozen verifier byte identity")
        checked("13 immutable external Git source/control bindings; unchanged frozen verifier")
        request=obj(e/"controls/request.json");m=obj(p/"source-manifest.json");receipt=obj(p/"result.json");hosted=obj(e/"hosted-result.json");inv=obj(e/"proof-invocation.json")
        need(request["enabled"] is True and request["baseline_commit"]==BASELINE and request["generation_commit"]==GENERATION,"request activation")
        need(request["rows"][0]["certificate"]==CELL and request["rows"][0]["actions"]==879,"requested original identity")
        need(m["source_commit"] is None and receipt["source_commit"] is None,"historical null source provenance")
        need(m["generated_sources_status"]=="RUN_GENERATED_NOT_YET_COMMITTED" and m["generator_source_commit"]==GENERATION and m["original_source_commit"]==ORIGINAL,"historical generated provenance")
        need(m["session_id"]==receipt["session_id"]==AUTHOR and m["claim_commit"]==receipt["claim_commit"]==request["claim_commit"]=="50def35ed3b9036420ee9523fc73c0c645632b32","original source owner/claim")
        need(read(e/"source-manifest.json")==read(p/"source-manifest.json") and sha(read(p/"source-manifest.json"))==receipt["source_manifest_sha256"]=="ab2dde61e2fdab4e900c399f803b0ed78900ee99810f8730459c2738da0f4ef0","manifest binding")
        need([x["module"] for x in m["sources"]]==MODULES and len(MODULES)==34 and m["axiom_targets"]==TARGETS and len(TARGETS)==51,"fixed source/target inventories")
        need(m["contract_module"]=="review.Row727Contract" and len(m["inputs"])==1,"literal contract/input inventory")
        available=set();source_map={}
        for s in m["sources"]+m["inputs"]:
            exact_path(s["path"]);data=read(project/s["path"]);match_bytes(data,s,s["path"]);source_map[s["path"]]=data
            if "module" in s:
                need(s["path"]==s["module"].replace(".","/")+".lean","source module path")
                code=code_only(data.decode())
                need(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b",code),"unapproved token "+s["path"])
                need(not re.search(r"(?m)^\s*(#(?:eval|reduce|check|print|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)",code),"unexpected source command")
                for line in re.findall(r"(?m)^\s*import\s+(.+)$",code):
                    for dep in line.split():need(dep in available or dep=="Init" or dep.startswith("Init."),"unbound import "+dep)
                available.add(s["module"])
                if s["path"].startswith(ROWPATH) or s["module"]=="review.Row727Contract":
                    need(read(e/"source-new"/s["path"])==data,"source-new/proof bytes "+s["path"])
        need(receipt["sources_before"]==receipt["sources_after"]==receipt["snapshot_sources_after"],"source snapshots changed")
        need([x["path"] for x in receipt["sources_before"]]==[x["path"] for x in m["sources"]+m["inputs"]],"snapshot inventory")
        for s in receipt["sources_before"]:
            match_bytes(source_map[s["path"]],s,"snapshot "+s["path"])
            if "source_audit" in s:need(s["source_audit"]["disallowed_tokens"]==[],"reported source audit")
        original=source_map["original/CellOrdinary17569.lean"].decode()
        need(sha(original.encode())==ORIGINAL_SHA and len(original.encode())==1214,"immutable original literal")
        final=source_map[ROWPATH+"Final.lean"].decode();contract=source_map["review/Row727Contract.lean"].decode()
        expected_types={"position":f"ordinaryRows[547]? = some 17569 ∧ ordinaryCells[547]? = some {CELL}","accepted":f"test .ordinary 17569 {CELL} = true","closed":"(searchMode 17569 53 .ordinary).unresolved = 0"}
        need(literal_types(original)==literal_types(final)==literal_types(contract,"_exact")==expected_types,"unchanged no-premise literal contracts")
        need(sha(final.encode())==FINAL_SHA and f"namespace {NS}" in final,"final source binding")
        for name in expected_types:need(f":= {NS}.{name}" in norm(contract),"independent exact witness "+name)
        pure=source_map["PureNumericDefault.lean"].decode()
        rowblock=re.search(r"def ordinaryRows\s*:\s*List Nat\s*:=\s*\[(.*?)\]",pure,re.S).group(1)
        rows=[int(x) for x in re.findall(r"\d+",rowblock)]
        expr=re.search(r"def ordinaryCells\s*:=([^\n]+)",pure).group(1)
        cellnames=re.findall(r"ordinary\d+",expr);cells=[]
        for name in cellnames:
            block=re.search(r"def "+name+r"\s*:\s*List Nat\s*:=\s*\[(.*?)\]",pure,re.S).group(1)
            cells += [int(x,16) for x in re.findall(r"0x[0-9a-fA-F]+",block)]
        need(len(rows)==len(cells)==849 and rows[547]==17569 and cells[547]==int(CELL,16),"original table binding")
        checked("All34 module sources, exact original table/certificate and three unchanged literal theorem types")
        cursors=obj(e/"row727-cursors.json");generated=obj(e/"row727-generated-manifest.json")
        need(cursors["session_id"]==AUTHOR and (cursors["row"],cursors["w"],cursors["e"],cursors["mode"],cursors["position"])==(727,17569,53,"ordinary",547),"cursor metadata")
        need(cursors["packed"]==int(CELL,16) and cursors["cutoff"]==2**51==2251799813685248 and cursors["actions"]==879 and cursors["chunk_fuel"]==32,"exact arbitrary-size cursor input")
        word=int(CELL,16)>>7;digits=[]
        while word:
            if word&1:digits.append(8);word>>=1
            else:digits.append(1 if word&2 else 0);word>>=2
        expanded=sum(d*9**i for i,d in enumerate(digits))
        need(len(digits)==879 and {str(d):digits.count(d) for d in set(digits)}=={"0":101,"1":261,"8":517},"encoded-only word identity")
        cs=cursors["cursors"];need(len(cs)==29 and cs[0]==[[[55,{"lower":2048,"tags":[31,223,607],"ratio":[1,1]}]],expanded] and cs[-1]==[[],0],"initial/terminal cursor exact")
        cursor_source=source_map[ROWPATH+"Cursors.lean"].decode()
        declarations=re.findall(r"(?ms)^def cursor(\d{2}) : Cursor :=\n  (.*?)(?=\n\n(?:def|theorem))",cursor_source)
        need([int(k) for k,_ in declarations]==list(range(29)),"all cursor literal definitions")
        for i,((_,literal),cursor) in enumerate(zip(declarations,cs)):
            need(literal==cursor_literal(cursor),"full cursor serialization "+str(i))
            need(cursor[1]==expanded//9**min(32*i,879),"encoded suffix "+str(i))
            need(i==28 or len(cursor[0])>0,"premature terminal cursor")
        need(generated["exact_actions"]==879 and generated["segments"]==28 and generated["segment_fuel"]==32 and generated["pending_counts"]==[len(c[0]) for c in cs],"historical generator summary")
        need(generated["original_manifest_index"]==727 and generated["original_position"]==547 and generated["original_source_sha256"]==ORIGINAL_SHA,"generator original identity")
        expected_rowpaths=[ROWPATH+"Cursors.lean"]+[ROWPATH+f"Segment{i:02}.lean" for i in range(28)]+[ROWPATH+"Final.lean"]
        need([x["path"] for x in generated["files"]]==expected_rowpaths,"generated file inventory")
        for s in generated["files"]:need(sha(source_map[s["path"]])==s["sha256"],"generated file digest")
        for i in range(28):
            seg=code_only(source_map[ROWPATH+f"Segment{i:02}.lean"].decode())
            expected=f"theorem segment{i:02} : checkSegment WitegSingleExceptions.filter 17569 53 .ordinary 2251799813685248 32 cursor{i:02} cursor{i+1:02} = true := by decide +kernel"
            need(expected in norm(seg),"exact segment "+str(i))
            need(len(re.findall(r"(?m)^theorem ",seg))==1,"unexpected segment theorem")
        chain=re.findall(r"checkSegment_preserves_residual WitegSingleExceptions\.filter 17569 53 \.ordinary\s+2251799813685248 32 cursor(\d{2}) cursor(\d{2}) segment(\d{2})",final)
        need(chain==[(f"{i:02}",f"{i+1:02}",f"{i:02}") for i in range(28)],"complete residual chain")
        need("_ = some 0 := rfl" in final and final.count("  · decide +kernel")==4,"terminal and all four original guards")
        need(f"apply test_of_residual .ordinary 17569 {CELL}" in final and "single _ _ _ accepted" in final,"original bridges")
        report["cursor_summary"]={"full_cursors":29,"full_field_states":sum(len(c[0]) for c in cs),"segments":28,"fuel_per_segment":32,"bounded_fuel_slots":896,"encoded_instructions":879,"measured_consumed_actions":None,"implicit_zero_action_count":None,"explanation":"879 is encoded-length metadata. Original checkpoints prove28 transitions of32 fuel slots through terminal([],0); they do not separately measure the consumed-action or implicit-zero count."}
        checked("Every full-state cursor, suffix,28 exact segments, terminal closure, all four original guards")
        runtime_bytes=read(p/"runtime-manifest.json");runtime=json.loads(runtime_bytes)
        need(runtime_bytes==read(e/"bootstrap/runtime-manifest.json") and sha(runtime_bytes)==receipt["runtime_manifest_sha256"]=="e857639b0d4e3742f3d0c468d56d5a6fa85d58728241e1f41a3852c203d5d66a","runtime manifest bytes")
        need(runtime["toolchain"]=="leanprover/lean4:v4.33.1" and runtime["compiler_commit"]==COMPILER_COMMIT and runtime["release_sha256"]==RELEASE_SHA,"official runtime identity")
        rtfiles=runtime["files"];need(len(rtfiles)==17505 and len({x["path"] for x in rtfiles})==17505,"runtime inventory")
        need(sum(x.get("bytes",0) for x in rtfiles)==3037354159,"runtime byte total")
        for name,digest in BINARIES.items():need(next(x for x in rtfiles if x["path"]==name)["sha256"]==digest,"genuine executable digest")
        for phase in [receipt["runtime_before"],receipt["runtime_after"],hosted["runtime_before_generation"]]:
            need(phase["status"]=="passed" and phase["binary_sha256"]==BINARIES and phase["compiler_commit"]==COMPILER_COMMIT and phase["release_sha256"]==RELEASE_SHA and phase["files_and_symlinks"]==17505 and phase["regular_file_bytes"]==3037354159,"runtime phase attestation")
        need(hosted["release_archive"]["sha256"]==RELEASE_SHA and hosted["release_archive"]["bytes"]==570405234,"official release archive")
        checked("Exact official release/compiler/binary manifest; unchanged before/after runtime attestations")
        base="/home/runner/work/_temp/e1052-row727-1754";sdk=base+"/lean-4.33.1-linux";proj=base+"/evidence/proof/project"
        strict=[sdk+"/bin/lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"]
        commands=obj(p/"commands.json");need(len(commands)==71,"exact proof command count")
        expected_commands=[("compiler-version",[sdk+"/bin/lean","--version"],30)]
        for module in MODULES:
            path=module.replace(".","/")+".lean"
            expected_commands += [("compile-"+module,strict+["-o",path[:-5]+".olean",path],300),("kernel-"+module,[sdk+"/bin/leanchecker","--verbose",module],300)]
        expected_commands += [("compile-axiom-audit",strict+["-o","VerificationAxiomAudit.olean","VerificationAxiomAudit.lean"],300),("kernel-axiom-audit",[sdk+"/bin/leanchecker","--verbose","VerificationAxiomAudit"],300)]
        expect_env={"LANG":"C.UTF-8","LC_ALL":"C.UTF-8","LEAN_PATH":proj,"PATH":sdk+"/bin:/usr/bin:/bin","TMPDIR":base+"/evidence/proof/tmp"}
        resource_samples=0;all_commands=[]
        def check_records(directory,records):
            nonlocal resource_samples
            for i,c in enumerate(records):
                need(c["index"]==i and c["status"]=="passed" and c["exit_code"]==0 and c["failure_reason"] is None,"failed/incomplete command "+str(i))
                need(c["rss_limit_mib"]==3500 and c["rss_sampling_seconds"]==0.2 and c["elapsed_seconds"]<=c["timeout_seconds"],"command bound")
                need(c["shell_display"]==shlex.join(c["argv"]),"command display")
                streams={}
                for stream in ["stdout","stderr","resources"]:
                    spec=c[stream];data=read(directory/exact_path(spec["path"]));match_bytes(data,spec,c["label"]+" "+stream);streams[stream]=data
                samples=[json.loads(x) for x in streams["resources"].splitlines()]
                need(samples and max(x["rss_bytes"] for x in samples)==c["peak_sampled_group_rss_bytes"]<=3500*1024**2,"resource peak reconciliation")
                need(all(type(x["rss_bytes"]) is int and x["rss_bytes"]>=0 and x["elapsed_seconds"]<=c["timeout_seconds"] for x in samples),"resource samples")
                need(all(samples[j]["elapsed_seconds"]<=samples[j+1]["elapsed_seconds"] for j in range(len(samples)-1)),"sample order")
                resource_samples+=len(samples);all_commands.append(c)
            return True
        check_records(p,commands)
        for c,(label,argv,timeout) in zip(commands,expected_commands):
            need(c["label"]==label and c["argv"]==argv and c["timeout_seconds"]==timeout,"exact original proof invocation "+label)
            need(c["cwd"]==proj and c["environment"]==expect_env,"isolated original proof environment")
            need(read(p/c["stderr"]["path"])==b"","proof stderr")
            out=read(p/c["stdout"]["path"])
            if label=="compiler-version":need(out==(VERSION+"\n").encode(),"exact compiler version")
            elif label.startswith("kernel-"):
                module=argv[-1];need(out==("replaying "+module+"\n").encode(),"exact target replay marker "+module)
            elif label!="compile-axiom-audit":need(out==b"","unexpected compiler diagnostics")
        for dirname,count in [("bootstrap",3),("generation",5)]:
            c=obj(e/dirname/"commands.json");need(len(c)==count,"bootstrap/generation inventory");check_records(e/dirname,c)
        boot=obj(e/"bootstrap/commands.json");gen=obj(e/"generation/commands.json")
        need([x["label"] for x in boot]==["download-official-lean","extract-official-lean","compiler-version-before-generation"],"original bootstrap commands")
        need([x["label"] for x in gen]==["generation-dependency-"+x for x in COMMON]+["untrusted-cursor-generator","untrusted-source-emitter"],"untrusted generation commands")
        need(gen[3]["argv"]==strict+["--run","GenerateRow727.lean"] and gen[4]["argv"]==["/usr/bin/python3","-I","emit_row727.py"],"original generator invocation")
        checked("All71 proof commands and8 bootstrap/generation records; streams, measured resource samples, strict flags and35 target replays")
        audit="".join("import "+x+"\n" for x in MODULES)+"\n"+"".join("#print axioms "+x+"\n" for x in TARGETS)
        audit_bytes=read(project/"VerificationAxiomAudit.lean")
        need(audit_bytes==audit.encode(),"exact independently enumerated axiom source")
        match_bytes(audit_bytes,receipt["axiom_audit_source"],"axiom source")
        text=read(p/commands[-2]["stdout"]["path"]).decode()
        pattern=re.compile(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]|'([^'\n]+)' does not depend on any axioms")
        reports=[];ranges=[]
        for a in pattern.finditer(text):
            name=a.group(1) or a.group(3);axioms=[x.strip() for x in (a.group(2) or "").split(",") if x.strip()]
            need(set(axioms)<=ALLOWED,"unapproved axiom "+name)
            reports.append({"declaration":name,"axioms":axioms});ranges.append(a.span())
        need([x["declaration"] for x in reports]==TARGETS and reports==receipt["axiom_reports"],"all51 named standard-only axiom reports")
        need(pattern.sub("",text).strip()=="","unexpected audit diagnostics")
        object_paths=sorted(x.replace(".","/")+".olean" for x in MODULES+["VerificationAxiomAudit"])
        need([x["path"] for x in receipt["objects"]]==object_paths,"35 exact native object records")
        for s in receipt["objects"]:match_bytes(read(project/s["path"]),s,"native object "+s["path"])
        actual_objects=sorted(str(x.relative_to(project)) for x in project.rglob("*") if x.is_file() and x.name.endswith((".olean",".olean.private",".olean.server",".ilean",".ir")))
        need(actual_objects==object_paths,"object payload inventory")
        sums=[]
        for line in read(p/"SHA256SUMS").decode().splitlines():
            digest,path=line.split("  ",1);exact_path(path);need(sha(read(p/path))==digest,"proof SHA256SUMS "+path);sums.append(path)
        need(len(sums)==len(set(sums)) and set(sums)=={str(x.relative_to(p)) for x in p.rglob("*") if x.is_file() and x.name!="SHA256SUMS"},"complete proof evidence index")
        checked("35 native object byte hashes, complete evidence checksum index and51 standard-only named axiom reports")
        need(sha(read(p/"result.json"))==RECEIPT_SHA and receipt["status"]=="passed" and receipt["commands_total"]==receipt["commands_passed"]==71,"terminal native receipt")
        need(receipt["compiler_version"]==VERSION and receipt["memory_mib"]==3500 and receipt["compile_seconds"]==receipt["kernel_seconds"]==300,"original gate policy")
        need(receipt["stock_checker_verdict"] is None and receipt["upstream_publication"] is None,"no unsupported registered/upstream verdict")
        need(inv["complete"] is True and inv["exit_code"]==0,"proof wrapper completed")
        for stream in ["stdout","stderr"]:match_bytes(read(e/("proof-wrapper."+stream)),inv[stream],"proof wrapper "+stream)
        need(read(e/"proof-wrapper.stderr")==b"","proof wrapper stderr")
        need(hosted["status"]=="passed" and hosted["failure"] is None and hosted["github_sha"]==ACTIVATION and hosted["github_run_id"]==str(RUN) and hosted["github_run_attempt"]=="1","wrapper terminal/API binding")
        need(hosted["proof_commands"]==71 and hosted["proof_modules"]==34 and hosted["named_axiom_reports"]==51 and hosted["literal_contracts"]==expected_types,"wrapper inventory")
        match_bytes(read(p/"result.json"),hosted["proof_result"],"wrapper proof receipt")
        need(hosted["generator_output_is_untrusted"] is True and hosted["registered_h3_proved"] is False and hosted["stock_checker_verdict"] is None,"original scope preserved")
        checked("Original wrapper/inner terminal results agree; historical scope/null/source-author fields retained")
        raw=read(root/"job.log");need(len(raw)==715690 and sha(raw)=="8484a2b832942853889f73a4c102bddccc084b081856733f017b50dea7433b25","external job log")
        records=[json.loads(line.split("E1052_EXPORT_JSON ",1)[1]) for line in raw.decode().splitlines() if "E1052_EXPORT_JSON " in line]
        need(len(records)==545,"original export record count")
        files={};chunks={};complete=[]
        for a in records:
            need(a["row"]==727,"wrong exported row")
            if a["kind"]=="file":
                name=exact_path(a["path"]);need(name not in files,"duplicate exported file");files[name]=a;chunks[name]={}
            elif a["kind"]=="chunk":
                name=a["path"];need(name in files and a["index"] not in chunks[name],"invalid duplicate export chunk");chunks[name][a["index"]]=a["text"]
            elif a["kind"]=="complete":complete.append(a)
            else:raise AssertionError("unknown exported record")
        export_manifest=obj(e/"log-export-manifest.json")
        need(len(files)==202 and len(complete)==1 and complete[0]["files"]==list(files.values())==export_manifest["files"] and export_manifest["complete"] is True,"complete external export")
        for name,spec in files.items():
            need(sorted(chunks[name])==list(range(spec["chunks"])),"missing export chunks "+name)
            data="".join(chunks[name][i] for i in range(spec["chunks"])).encode()
            match_bytes(data,spec,"job log "+name);need(data==read(e/name),"external joblog/artifact disagreement "+name)
        checked("All545 external job-log records reconstruct202 exact original archive files")
        report.update(status="passed",artifact={"id":ARTIFACT,**binding(archive)},run_id=RUN,job_id=JOB,activation_commit=ACTIVATION,source_commit_historical=None,generator_source_commit=GENERATION,original_source_commit=ORIGINAL,proof_receipt=binding(read(p/"result.json")),hosted_receipt=binding(read(e/"hosted-result.json")),full_literal_contracts=expected_types,module_count=35,strict_compiles=35,target_native_replays=35,proof_command_count=71,auxiliary_bootstrap_generation_commands=8,axiom_reports=51,resource_samples=resource_samples,peak_sampled_group_rss_bytes=max(c["peak_sampled_group_rss_bytes"] for c in commands),max_proof_command_seconds=max(c["elapsed_seconds"] for c in commands),source_attachment_paths=expected_rowpaths,no_source_or_generator_rerun=True,registered_h3_proved=False,stock_checker_verdict=None,upstream_publication=None)
    except BaseException as exc:
        report.update(status="failed",failure={"type":type(exc).__name__,"message":str(exc)})
    report.update(finished_utc=datetime.now(timezone.utc).isoformat(),elapsed_seconds=time.monotonic()-start,reader_sha256=sha(read(Path(__file__))))
    output=root/"primary-authentication.json"
    need(not output.exists(),"refusing to overwrite previous authentication evidence")
    output.write_bytes((json.dumps(report,indent=2,sort_keys=True)+"\n").encode())
    print(json.dumps(report,sort_keys=True))
    return 0 if report["status"]=="passed" else 1
if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("--evidence",type=Path,default=Path(__file__).resolve().parent)
    sys.exit(main(parser.parse_args().evidence))

