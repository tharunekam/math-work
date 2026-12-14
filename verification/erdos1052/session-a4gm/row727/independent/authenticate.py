#!/usr/bin/env python3
"""Independent post-hoc authentication of original row727; no Lean execution."""
import argparse,collections,datetime,hashlib,json,os,pathlib,re,shlex,stat,sys,zipfile
P=argparse.ArgumentParser()
P.add_argument("--zip",required=True,type=pathlib.Path)
P.add_argument("--bindings",required=True,type=pathlib.Path)
P.add_argument("--log",required=True,type=pathlib.Path)
P.add_argument("--output",required=True,type=pathlib.Path)
P.add_argument("--runtime",type=pathlib.Path)
A=P.parse_args()
A.output.mkdir(parents=True,exist_ok=True)
CHECKS=[]
def req(ok,name):
    if not ok: raise AssertionError(name)
    CHECKS.append(name)
def identity(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def bound(b,s):
    a=identity(b)
    return all(a[k]==s[k] for k in a if k in s)
def digest_file(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""): h.update(b)
    return h.hexdigest()
def save(name,o):
    (A.output/name).write_text(json.dumps(o,indent=2,sort_keys=True)+"\n")
def safe(s):
    p=pathlib.PurePosixPath(s)
    return bool(s) and not p.is_absolute() and ".." not in p.parts and "." not in p.parts and "\\" not in s and str(p)==s
def deny_process(event,args):
    if event in ("subprocess.Popen","os.system","os.posix_spawn","os.fork"):
        raise RuntimeError("Independent reader may not launch a process")
sys.addaudithook(deny_process)
SESSION="sess-20261214-0557-1754"
HEAD="72bb323ed92c56886748ae348e03c467c2f6319c"
BASE="32049b3a952a5d78df0eb3d8497e9c4c9f778a66"
GEN="42ba8c49f05e34655ab3630cf9f9aa971e715255"
CLAIM="50def35ed3b9036420ee9523fc73c0c645632b32"
ORIGINAL="61fa3e91347285df3e135ed9ecc204f34b9a0f56"
VERSION="Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
RELEASE="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
VERIFIER="d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
BINARIES={"bin/lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550","bin/leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
NS="E1052Session1754.Row727"; MOD="lemmas."+NS
WORK="/home/runner/work/_temp/e1052-row727-1754"
PROJECT=WORK+"/evidence/proof/project"
TOOLCHAIN=WORK+"/lean-4.33.1-linux"
EVIDENCE="e1052-row727-1754/evidence/"
REPORT={"schema_version":1,"reviewer_session":"sess-20261214-0603-a4gm","original_author_session":SESSION,"status":"FAILED_OR_INCOMPLETE","reviewer_executed_lean":False,"reviewer_generated_witness":False,"source_modified":False}
try:
    B=json.loads(A.bindings.read_bytes())
    req(B["original_control"]==HEAD,"independently_fetched_control_pin")
    raw=A.zip.read_bytes(); zi=identity(raw)
    req(zi["bytes"]==5900112 and zi["sha256"]=="dae226edcfac0a1f4115cc3bff7491e810a96afd763c9042a53c77326dab3abd","genuine_zip_digest_and_size")
    D={}; inventory=[]
    with zipfile.ZipFile(A.zip) as z:
        req(len(z.infolist())==365,"exact_365_zip_entries")
        for x in z.infolist():
            req(safe(x.filename) and x.filename not in D and not x.is_dir() and not stat.S_ISLNK(x.external_attr>>16),"safe_unique_zip_entry:"+x.filename)
            b=z.read(x)
            D[x.filename]=b; inventory.append(dict(path=x.filename,zip_crc32=x.CRC,**identity(b)))
    req(sum(len(x) for x in D.values())==22014901,"exact_expanded_byte_total")
    def raw(p): return D[EVIDENCE+p]
    def data(p): return json.loads(raw(p))
    def text(p): return raw(p).decode("utf-8")
    req(D["e1052-preflight-727/stdout.txt"]==D["e1052-preflight-727/stderr.txt"]==b"","preflight_syntax_streams_clean")
    jobs=B["job_api"]["jobs"]; artifacts=B["artifact_api"]["artifacts"]
    req(len(jobs)==len(artifacts)==1,"singular_actual_job_and_artifact")
    job,artifact=jobs[0],artifacts[0]
    req(job["id"]==151522256000 and job["run_id"]==49251444694 and job["status"]=="completed" and job["conclusion"]=="success","terminal_actual_job")
    req(all(x["status"]=="completed" and x["conclusion"]=="success" for x in job["steps"]),"all_job_steps_successful")
    req(artifact["id"]==16734491792 and artifact["size_in_bytes"]==zi["bytes"] and artifact["digest"]=="sha256:"+zi["sha256"] and artifact["workflow_run"]["id"]==49251444694 and artifact["workflow_run"]["head_sha"]==HEAD,"actual_zip_matches_external_artifact_api")
    req(len(B["external_sources"])==13,"all_external_source_binding_records")
    for x in B["external_sources"]:
        req(bound(raw(x["artifact"]),x),"external_git_binding:"+x["commit"]+":"+x["path"])
    req(set(x["commit"] for x in B["external_sources"])=={HEAD,BASE,GEN,ORIGINAL},"all_four_external_source_origins")
    request=data("controls/request.json"); host=data("hosted-result.json"); result=data("proof/result.json")
    source=data("source-manifest.json"); commands=data("proof/commands.json"); generated=data("row727-generated-manifest.json")
    req(raw("source-manifest.json")==raw("proof/source-manifest.json"),"identical_source_manifest_copies")
    req(raw("controls/frozen-verify.py")==raw("proof/verify.py") and identity(raw("proof/verify.py"))["sha256"]==VERIFIER,"unchanged_accepted_verifier_bytes")
    req(host["status"]==result["status"]=="passed" and host["failure"] is None and "failure" not in result,"original_actual_results_passed")
    req(host["github_sha"]==HEAD and host["github_run_id"]=="49251444694" and host["github_run_attempt"]=="1" and host["session"]==SESSION,"original_workflow_provenance")
    req(source["session_id"]==result["session_id"]==SESSION and source["claim_commit"]==result["claim_commit"]==CLAIM,"original_source_authorship_and_claim")
    req(source["source_commit"] is None and result["source_commit"] is None and source["generated_sources_status"]=="RUN_GENERATED_NOT_YET_COMMITTED","preserved_null_source_commit_provenance")
    req(source["generator_source_commit"]==GEN and source["original_source_commit"]==ORIGINAL,"frozen_generation_and_original_sources")
    req(host["registered_h3_proved"] is False and host["stock_checker_verdict"] is None and result["stock_checker_verdict"] is None and result["upstream_publication"] is None,"no_whole_problem_or_stock_verdict_inference")
    req(host["artifact_archive_independently_authenticated"] is False and host["native_objects_independently_downloaded"] is False and host["independent_result_review"]=="PENDING_AFTER_ACTUAL_RUN","historical_pending_review_metadata_retained")
    req(identity(raw("proof/result.json"))["sha256"]=="01475b69e8a39219be43f73cc773d23b2d86a4f3f35094221d2ffb3c01c71e77" and bound(raw("proof/result.json"),host["proof_result"]),"exact_original_proof_result")
    req(result["runner_sha256"]==VERIFIER and result["source_manifest_sha256"]==identity(raw("source-manifest.json"))["sha256"],"proof_result_source_and_verifier_pins")
    req(request["enabled"] is True and request["baseline_commit"]==BASE and request["generation_commit"]==GEN and request["original_commit"]==ORIGINAL and request["claim_commit"]==CLAIM,"enabled_original_request_exact_pins")
    req(len(request["rows"])==1,"only_claimed_row_in_request")
    row=request["rows"][0]; cell=int(row["certificate"],16)
    req((row["row"],row["mode"],row["base"],row["table_index"],row["exponent"],row["actions"],row["segments"],row["fuel"],row["cutoff"])==(727,"ordinary",17569,547,53,879,28,32,2251799813685248),"exact_original_row_parameters")
    req(cell%128==51 and 2**51==row["cutoff"],"original_cutoff_field")
    expected_modules=["PureNumericDefault","lemmas.H3ResidualF2f3.Composition","lemmas.H3SegmentedF2f3.Adapter",MOD+".Cursors"]+[MOD+f".Segment{i:02}" for i in range(28)]+[MOD+".Final","review.Row727Contract"]
    req(len(source["sources"])==34 and [x["module"] for x in source["sources"]]==expected_modules,"fixed_ordered_34_module_manifest")
    req(source["contract_module"]=="review.Row727Contract" and len(source["inputs"])==1 and source["inputs"][0]["path"]=="original/CellOrdinary17569.lean","independent_literal_contract_and_original_input")
    # Read-only source scanner. Nested comments and strings are masked; no Lean is evaluated.
    def code_only(s):
        out=list(s);i=0;depth=0;line=False;quoted=False
        while i<len(s):
            pair=s[i:i+2];c=s[i]
            if line:
                if c=="\n":line=False
                else:out[i]=" "
            elif depth:
                if pair=="/-":out[i:i+2]="  ";depth+=1;i+=1
                elif pair=="-/":out[i:i+2]="  ";depth-=1;i+=1
                elif c!="\n":out[i]=" "
            elif quoted:
                if c=="\\" and i+1<len(s):out[i:i+2]="  ";i+=1
                else:
                    if c=='"':quoted=False
                    if c!="\n":out[i]=" "
            elif pair=="--":out[i:i+2]="  ";line=True;i+=1
            elif pair=="/-":out[i:i+2]="  ";depth=1;i+=1
            elif c=='"':out[i]=" ";quoted=True
            i+=1
        req(not depth and not quoted,"well_formed_source_comments_and_strings")
        return "".join(out)
    available=set();audited=[]
    for entry in source["sources"]+source["inputs"]:
        path=entry["path"]; b=raw("proof/project/"+path)
        req(safe(path) and bound(b,entry),"source_manifest_exact:"+path)
        a={"path":path,**identity(b)}
        if "module" in entry:
            module=entry["module"]; code=code_only(b.decode())
            req(path==module.replace(".","/")+".lean" and module not in available,"unique_module_path:"+module)
            req(re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b",code) is None,"no_unsound_source_tokens:"+module)
            req(re.search(r"(?m)^\s*(?:#(?:eval|reduce|check|print|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)",code) is None,"no_executable_source_commands:"+module)
            options=re.findall(r"\bset_option\s+(warningAsError|Elab\.async)\s+(\S+)",code)
            req(all(x in [("warningAsError","true"),("Elab.async","false")] for x in options),"strict_source_options:"+module)
            imports=[]
            for line in code.splitlines():
                m=re.fullmatch(r"\s*import\s+(.+?)\s*",line)
                if m: imports.extend(m.group(1).split())
            req(bool(imports) and all(x=="Init" or x.startswith("Init.") or x in available for x in imports),"ordered_closed_imports:"+module)
            a["source_audit"]={"module":module,"imports":imports,"disallowed_tokens":[],"strict_options_preserved":True}
            available.add(module)
        audited.append(a)
    req(audited==result["sources_before"]==result["sources_after"]==result["snapshot_sources_after"],"all_35_original_source_snapshots_unchanged")
    expected_names=request["dependency_axiom_targets"]+[NS+"."+n for n in ["initial","cutoff_exact"]+[f"segment{i:02}" for i in range(28)]+["residual_closed","position","accepted","closed"]]+[NS+"Review."+n+"_exact" for n in ["position","accepted","closed"]]
    req(len(expected_names)==51 and len(set(expected_names))==51 and source["axiom_targets"]==expected_names,"exact_51_named_axiom_targets")
    audit="".join("import "+m+"\n" for m in expected_modules)+"\n"+"".join("#print axioms "+n+"\n" for n in expected_names)
    req(raw("proof/project/VerificationAxiomAudit.lean")==audit.encode() and bound(audit.encode(),result["axiom_audit_source"]),"exact_generated_audit_source")
    project_prefix=EVIDENCE+"proof/project/"
    object_paths={x["path"] for x in result["objects"]}
    req(len(object_paths)==len(result["objects"])==35,"35_unique_recorded_objects")
    expected_oleans={x.replace(".","/")+".olean" for x in expected_modules+["VerificationAxiomAudit"]}
    req(object_paths==expected_oleans,"all_compiled_objects_accounted")
    for x in result["objects"]:req(bound(raw("proof/project/"+x["path"]),x),"actual_object_hash:"+x["path"])
    expected_project={x["path"] for x in source["sources"]+source["inputs"]}|{"VerificationAxiomAudit.lean"}|object_paths
    req({x[len(project_prefix):] for x in D if x.startswith(project_prefix)}==expected_project,"complete_project_inventory_no_extra_code_or_objects")
    # The frozen proof-wide index binds all bytes including the final receipt.
    sums={}
    for line in text("proof/SHA256SUMS").splitlines():
        h,p=line.split("  ",1);req(p not in sums and safe(p),"unique_proof_index:"+p);sums[p]=h
    proof_prefix=EVIDENCE+"proof/"
    expected_index={p[len(proof_prefix):] for p in D if p.startswith(proof_prefix)}-{"SHA256SUMS"}
    req(set(sums)==expected_index,"complete_proof_SHA256SUMS_inventory")
    for p,h in sums.items():req(identity(raw("proof/"+p))["sha256"]==h,"proof_index_hash:"+p)
    # Runtime files were checked by the original verifier before and after the run.
    req(raw("bootstrap/runtime-manifest.json")==raw("proof/runtime-manifest.json"),"identical_full_runtime_manifest_copies")
    runtime=data("proof/runtime-manifest.json"); runtime_id=identity(raw("proof/runtime-manifest.json"))
    req(runtime_id["sha256"]==result["runtime_manifest_sha256"]=="e857639b0d4e3742f3d0c468d56d5a6fa85d58728241e1f41a3852c203d5d66a" and bound(raw("proof/runtime-manifest.json"),host["runtime_manifest"]),"exact_runtime_manifest_digest")
    req(runtime["compiler_commit"]=="819816b2e0a3bf405af45ae5c7af2491d8f5bee6" and runtime["toolchain"]=="leanprover/lean4:v4.33.1" and runtime["release_sha256"]==RELEASE,"canonical_runtime_pins")
    req(runtime["release_url"]=="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst","canonical_runtime_release_url")
    rf=runtime["files"]; req(len(rf)==17505 and len({x["path"] for x in rf})==17505 and all(safe(x["path"]) for x in rf),"full_runtime_inventory")
    req(sum(x["bytes"] for x in rf if x["kind"]=="file")==3037354159,"runtime_regular_byte_total")
    bypath={x["path"]:x for x in rf}
    req("lib/lean/Init.olean" in bypath and all(bypath[p]["sha256"]==h for p,h in BINARIES.items()),"exact_runtime_lean_checker_and_Init")
    for r in [host["runtime_before_generation"],result["runtime_before"],result["runtime_after"]]:
        req(r["status"]=="passed" and r["files_and_symlinks"]==17505 and r["regular_file_bytes"]==3037354159 and r["binary_sha256"]==BINARIES and r["release_sha256"]==RELEASE and r["compiler_commit"]==runtime["compiler_commit"],"recorded_full_runtime_check")
    req(host["release_archive"]["sha256"]==RELEASE and host["release_archive"]["bytes"]==570405234,"original_official_release_archive_binding")
    local_runtime=None
    if A.runtime is not None:
        req(A.runtime.is_dir(),"existing_local_official_runtime")
        for x in rf:
            path=A.runtime/x["path"]
            if x["kind"]=="file":
                req(path.is_file() and not path.is_symlink() and path.stat().st_size==x["bytes"] and digest_file(path)==x["sha256"],"independent_local_runtime_file:"+x["path"])
            else:
                req(x["kind"]=="symlink" and path.is_symlink() and os.readlink(path)==x["target"],"independent_local_runtime_symlink:"+x["path"])
        local_runtime={"scope":"Byte/hash comparison with an already-present independent installation of the same official release; no executable launched.","files_and_symlinks":len(rf),"regular_file_bytes":3037354159,"path":str(A.runtime)}
    req(host["compiler_version"]==result["compiler_version"]==VERSION,"exact_compiler_version_receipts")
    peak=0;samples_count=0;command_summaries=[]
    def command_records(group,expected_count):
        global peak,samples_count
        records=data(group+"/commands.json")
        req(len(records)==expected_count and [x["index"] for x in records]==list(range(expected_count)),"complete_command_order:"+group)
        last=None
        for c in records:
            label=c["label"];req(c["status"]=="passed" and c["exit_code"]==0 and c["failure_reason"] is None,"actual_command_exit:"+group+":"+label)
            req(c["rss_limit_mib"]==3500 and c["rss_sampling_seconds"]==0.2 and c["timeout_seconds"] in [30,300],"original_command_resource_limits:"+group+":"+label)
            req(c["shell_display"]==shlex.join(c["argv"]),"exact_command_display:"+group+":"+label)
            start=datetime.datetime.fromisoformat(c["started_utc"]);end=datetime.datetime.fromisoformat(c["finished_utc"])
            req(start<=end and (last is None or start>=last),"sequential_actual_command_times:"+group+":"+label);last=end
            req(0<=c["elapsed_seconds"]<=c["timeout_seconds"]+0.5,"command_wall_bound:"+group+":"+label)
            for key in ["stdout","stderr","resources"]:
                item=c[key];req(safe(item["path"]) and bound(raw(group+"/"+item["path"]),item),"raw_command_binding:"+group+":"+label+":"+key)
            samples=[json.loads(x) for x in text(group+"/"+c["resources"]["path"]).splitlines()]
            req(bool(samples) and all(x["rss_bytes"]>=0 and x["elapsed_seconds"]>=0 and isinstance(x["pids"],list) and all(type(y)is int and y>0 for y in x["pids"]) for x in samples),"actual_resource_samples:"+group+":"+label)
            req([x["elapsed_seconds"] for x in samples]==sorted(x["elapsed_seconds"] for x in samples),"resource_sample_order:"+group+":"+label)
            p=max(x["rss_bytes"] for x in samples); req(p==c["peak_sampled_group_rss_bytes"] and p<=3500*1048576,"exact_sampled_RSS_peak:"+group+":"+label)
            req(samples[-1]["elapsed_seconds"]<=c["elapsed_seconds"]+0.1,"resource_samples_within_command:"+group+":"+label)
            peak=max(peak,p);samples_count+=len(samples)
            command_summaries.append({"group":group,"index":c["index"],"label":label,"exit_code":c["exit_code"],"elapsed_seconds":c["elapsed_seconds"],"peak_sampled_group_rss_bytes":p,"samples":len(samples)})
        return records
    boot=command_records("bootstrap",3);gen=command_records("generation",5);proof=command_records("proof",71)
    req([x["label"] for x in boot]==["download-official-lean","extract-official-lean","compiler-version-before-generation"],"bootstrap_command_inventory")
    req([x["label"] for x in gen]==["generation-dependency-"+m for m in expected_modules[:3]]+["untrusted-cursor-generator","untrusted-source-emitter"],"untrusted_generation_command_inventory")
    strict=[TOOLCHAIN+"/bin/lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"]
    req(boot[0]["argv"]==["curl","-fL","--retry","3","--connect-timeout","30","--max-time","290","-o",WORK+"/lean.tar.zst",runtime["release_url"]],"original_download_command")
    req(boot[1]["argv"]==["tar","--zstd","-xf",WORK+"/lean.tar.zst","-C",WORK],"original_extract_command")
    req(boot[2]["argv"]==[TOOLCHAIN+"/bin/lean","--version"] and text("bootstrap/"+boot[2]["stdout"]["path"])==VERSION+"\n" and raw("bootstrap/"+boot[2]["stderr"]["path"])==b"","generation_runtime_version")
    for i,m in enumerate(expected_modules[:3]):
        path=m.replace(".","/")+".lean";req(gen[i]["argv"]==strict+["-o",path[:-5]+".olean",path],"exact_generation_dependency_command:"+m)
    req(gen[3]["argv"]==strict+["--run","GenerateRow727.lean"] and gen[4]["argv"]==["/usr/bin/python3","-I","emit_row727.py"],"untrusted_generation_and_emission_commands")
    req(all(raw("generation/"+c["stderr"]["path"])==b"" for c in gen),"generation_stderr_clean")
    labels=["compiler-version"]+[prefix+m for m in expected_modules for prefix in ["compile-","kernel-"]]+["compile-axiom-audit","kernel-axiom-audit"]
    req(len(proof)==result["commands_total"]==result["commands_passed"]==host["proof_commands"]==71 and [c["label"] for c in proof]==labels,"exact_71_actual_proof_commands")
    env={"PATH":TOOLCHAIN+"/bin:/usr/bin:/bin","LEAN_PATH":PROJECT,"LANG":"C.UTF-8","LC_ALL":"C.UTF-8","TMPDIR":WORK+"/evidence/proof/tmp"}
    req(all(c["cwd"]==PROJECT and c["environment"]==env for c in proof),"isolated_proof_only_environment")
    req(proof[0]["argv"]==[TOOLCHAIN+"/bin/lean","--version"] and proof[0]["timeout_seconds"]==30 and text("proof/"+proof[0]["stdout"]["path"])==VERSION+"\n","actual_proof_version_command")
    for i,m in enumerate(expected_modules+["VerificationAxiomAudit"]):
        c,k=proof[1+2*i:3+2*i];path=m.replace(".","/")+".lean"
        req(c["argv"]==strict+["-o",path[:-5]+".olean",path] and c["timeout_seconds"]==300,"actual_strict_compile:"+m)
        req(k["argv"]==[TOOLCHAIN+"/bin/leanchecker","--verbose",m] and k["timeout_seconds"]==300,"actual_native_target_replay:"+m)
        req("replaying "+m in text("proof/"+k["stdout"]["path"]),"actual_native_replay_marker:"+m)
        if m!="VerificationAxiomAudit":req(raw("proof/"+c["stdout"]["path"])==b"","clean_compile_stdout:"+m)
    req(all(raw("proof/"+c["stderr"]["path"])==b"" for c in proof),"all_proof_stderr_empty")
    req(result["memory_mib"]==3500 and result["compile_seconds"]==result["kernel_seconds"]==300,"original_proof_budgets_preserved")
    invocation=data("proof-invocation.json")
    req(invocation["complete"] is True and invocation["exit_code"]==0 and invocation["per_child_limits_enforced_by_frozen_verifier"] is True,"frozen_verifier_invocation_complete")
    expected_inv=["/usr/bin/python3","-I","/home/runner/work/math-work/math-work/baseline/verification/erdos1052/session-7a76/row607/harness/verify.py","--source-root",WORK+"/generation-project","--manifest",WORK+"/generation-project/source-manifest.json","--manifest-sha256",result["source_manifest_sha256"],"--toolchain",TOOLCHAIN,"--runtime-manifest",TOOLCHAIN+"/runtime-manifest.json","--runtime-manifest-sha256",result["runtime_manifest_sha256"],"--output",WORK+"/evidence/proof","--memory-mib","3500","--compile-seconds","300","--kernel-seconds","300"]
    req(invocation["argv"]==expected_inv and invocation["cwd"]==WORK,"exact_recorded_proof_invocation")
    req(bound(raw("proof-wrapper.stdout"),invocation["stdout"]) and bound(raw("proof-wrapper.stderr"),invocation["stderr"]) and raw("proof-wrapper.stderr")==b"","original_wrapper_raw_streams")
    # Exact output contract, with every original name present once.
    axtext=text("proof/"+proof[-2]["stdout"]["path"])
    pattern=r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]|'([^'\n]+)' does not depend on any axioms"
    reports=[]
    for m in re.finditer(pattern,axtext,re.MULTILINE):
        reports.append({"declaration":m.group(1) or m.group(3),"axioms":[v.strip() for v in (m.group(2) or "").split(",") if v.strip()]})
    req([r["declaration"] for r in reports]==expected_names and len(reports)==51,"exact_actual_named_axiom_reports")
    req(all(set(r["axioms"])<={"propext","Classical.choice","Quot.sound"} for r in reports) and "sorryAx" not in axtext and reports==result["axiom_reports"],"standard_axioms_only")
    # Full literal-cursor parser uses Python arbitrary-precision integers throughout.
    cur=data("row727-cursors.json")
    req((cur["session_id"],cur["row"],cur["w"],cur["e"],cur["mode"],cur["position"],cur["packed"],cur["cutoff"],cur["actions"],cur["chunk_fuel"])==(SESSION,727,17569,53,"ordinary",547,cell,2**51,879,32),"exact_cursor_metadata")
    cursors=cur["cursors"];req(len(cursors)==29 and cursors[-1]==[[],0],"29_full_cursors_and_exact_terminal")
    def parse_cursor(s):
        tokens=re.findall(r"\s*(some|none|\d+|[()[\],⟨⟩])",s)
        req("".join(tokens)==re.sub(r"\s+","",s),"cursor_literal_has_only_allowed_tokens")
        pos=0
        def pop(w=None):
            nonlocal pos
            req(pos<len(tokens),"cursor_token_available");v=tokens[pos];pos+=1
            req(w is None or v==w,"cursor_token:"+str(w))
            return v
        def nat():
            t=pop();req(t.isdigit(),"cursor_natural_literal");return int(t)
        def natlist():
            pop("[");a=[]
            if tokens[pos]!="]":
                a.append(nat())
                while tokens[pos]==",":pop(",");a.append(nat())
            pop("]");return a
        def item():
            pop("(");d=nat();pop(",");kind=pop()
            if kind=="none":state=None
            else:
                req(kind=="some","cursor_option_constructor");pop("⟨");lower=nat();pop(",");tags=natlist();pop(",");pop("⟨");num=nat();pop(",");den=nat();pop("⟩");pop("⟩")
                state={"lower":lower,"tags":tags,"ratio":[num,den]}
            pop(")");return [d,state]
        pop("(");pop("[");items=[]
        if tokens[pos]!="]":
            items.append(item())
            while tokens[pos]==",":pop(",");items.append(item())
        pop("]");pop(",");word=nat();pop(")");req(pos==len(tokens),"cursor_complete_literal")
        return [items,word]
    cursor_text=text("proof/project/"+MOD.replace(".","/")+"/Cursors.lean")
    matches=list(re.finditer(r"(?ms)^def cursor(\d\d) : Cursor :=\s*(.*?)\s*(?=^def |^theorem |^end )",cursor_text))
    req([int(m.group(1)) for m in matches]==list(range(29)),"all_ordered_cursor_literal_definitions")
    for i,m in enumerate(matches):req(parse_cursor(m.group(2))==cursors[i],"full_field_cursor_literal:"+str(i))
    code=0;power=1;word=cell>>7;digits=[]
    while word:
        if word&1:d=8;word>>=1
        else:d=1 if word&2 else 0;word>>=2
        digits.append(d);code+=power*d;power*=9
    req(len(digits)==879 and dict(collections.Counter(map(str,digits)))==generated["action_counts"],"encoded_instruction_count_and_digit_multiset")
    req(cursors[0]==[[[55,{"lower":2048,"tags":[31,223,607],"ratio":[1,1]}]],code],"exact_original_initial_cursor")
    req(all(c[1]==code//(9**min(i*32,879)) and (i==28 or len(c[0])>0) for i,c in enumerate(cursors)),"all_encoded_code_suffixes_and_nonterminal_work")
    req(generated["session_id"]==SESSION and generated["original_manifest_index"]==727 and generated["original_position"]==547 and generated["exact_actions"]==879 and generated["segments"]==28 and generated["segment_fuel"]==32 and generated["pending_counts"]==[len(c[0]) for c in cursors],"original_generated_metadata_preserved")
    expected_generated=[x["path"] for x in source["sources"][3:-1]]
    req([x["path"] for x in generated["files"]]==expected_generated and len(generated["files"])==30,"30_exact_emitted_modules")
    for x in generated["files"]:
        req(raw("source-new/"+x["path"])==raw("proof/project/"+x["path"]) and identity(raw("proof/project/"+x["path"]))["sha256"]==x["sha256"],"emitted_and_compiled_source_identical:"+x["path"])
    req(raw("source-new/review/Row727Contract.lean")==raw("proof/project/review/Row727Contract.lean"),"emitted_and_compiled_contract_identical")
    norm=lambda s:" ".join(s.split())
    def signatures(s,suffix=""):
        ms=re.findall(r"(?ms)^theorem (position|accepted|closed)"+re.escape(suffix)+r"\s*:\s*(.*?)\s*:=",s)
        req(len(ms)==3 and {n for n,_ in ms}=={"position","accepted","closed"},"exact_three_literal_signatures"+suffix)
        return {n:norm(t) for n,t in ms}
    original=text("proof/project/original/CellOrdinary17569.lean")
    final=text("proof/project/"+MOD.replace(".","/")+"/Final.lean")
    contract=text("proof/project/review/Row727Contract.lean")
    sig=signatures(original)
    req(signatures(final)==signatures(contract,"_exact")==sig==host["literal_contracts"],"unchanged_original_three_literal_contracts")
    req(sig["accepted"]=="test .ordinary 17569 "+row["certificate"]+" = true" and sig["closed"]=="(searchMode 17569 53 .ordinary).unresolved = 0","literal_original_acceptance_and_closure")
    for n in ["position","accepted","closed"]:
        req(re.search(r":=\s*"+re.escape(NS+"."+n)+r"\s*(?:\n|$)",contract) is not None,"independent_exact_contract_witness:"+n)
    for i in range(28):
        segment=text("proof/project/"+MOD.replace(".","/")+f"/Segment{i:02}.lean")
        claim="theorem segment%02d : checkSegment WitegSingleExceptions.filter 17569 53 .ordinary 2251799813685248 32 cursor%02d cursor%02d = true := by decide +kernel"%(i,i,i+1)
        req(claim in norm(segment),"exact_full_cursor_segment_obligation:"+str(i))
        req(re.findall(r"(?m)^theorem\s+(\w+)",segment)==[f"segment{i:02}"],"single_segment_declaration:"+str(i))
    req(re.findall(r"(?m)^import (.+)$",final)==[MOD+f".Segment{i:02}" for i in range(28)],"all_segment_imports_in_order")
    links=re.findall(r"checkSegment_preserves_residual WitegSingleExceptions\.filter 17569 53 \.ordinary\s+2251799813685248 32 cursor(\d\d) cursor(\d\d) segment(\d\d)",final)
    req(links==[(f"{i:02}",f"{i+1:02}",f"{i:02}") for i in range(28)],"all_28_ordered_residual_links")
    req(re.findall(r"(?m)^theorem\s+(\w+)",final)==["residual_closed","position","accepted","closed"],"exact_final_declaration_inventory")
    req("theorem residual_closed : rowResidual cursor00 = some 0 := by" in final and "_ = some 0 := rfl" in final,"exact_empty_terminal_residual")
    accepted_body=final.split("theorem accepted :",1)[1].split("theorem closed :",1)[0]
    req("apply test_of_residual .ordinary 17569 "+row["certificate"] in accepted_body and accepted_body.count("· decide +kernel")==4,"all_four_original_guards_proved")
    req("rw [cutoff_exact]" in accepted_body and "rw [initial] at h" in accepted_body and "exact h" in accepted_body,"initial_and_cutoff_bridges_used")
    req("single _ _ _ accepted" in final,"closure_from_original_numeric_acceptance")
    req("WitegNumericInstructions.expand ("+row["certificate"]+" >>> 7)" in cursor_text and cursor_text.count(":= by decide +kernel")==2,"exact_initial_and_cutoff_kernel_obligations")
    # Decode every log export independently, preserving raw text and large integers as bytes.
    log=A.log.read_bytes();req(len(log)==715690 and hashlib.sha256(log).hexdigest()=="8484a2b832942853889f73a4c102bddccc084b081856733f017b50dea7433b25","independently_fetched_raw_job_log")
    metadata={};chunks={};complete=[];log_records=0
    for line in log.decode().splitlines():
        marker="E1052_EXPORT_JSON "
        if marker not in line:continue
        tail=line.split(marker,1)[1]
        if not tail.startswith("{"):continue
        x=json.loads(tail);req(x["row"]==727,"log_export_row_identity");log_records+=1
        if x["kind"]=="file":
            req(x["path"] not in metadata,"unique_export_file:"+x["path"]);metadata[x["path"]]=x
        elif x["kind"]=="chunk":
            slot=chunks.setdefault(x["path"],{});req(x["index"] not in slot,"unique_export_chunk:"+x["path"]+":"+str(x["index"]));slot[x["index"]]=x["text"]
        elif x["kind"]=="complete":complete.append(x)
        else:req(False,"unknown_export_record_kind")
    req(len(complete)==1 and complete[0]["files"]==list(metadata.values()),"single_complete_export_inventory")
    req(data("log-export-manifest.json")=={"row":727,"files":list(metadata.values()),"complete":True},"exact_original_export_manifest")
    req(set(metadata)==set(chunks),"all_export_files_have_chunks")
    total_chunks=0
    for p,x in metadata.items():
        seq=chunks[p];req(set(seq)==set(range(x["chunks"])),"complete_export_chunks:"+p)
        b="".join(seq[i] for i in range(x["chunks"])).encode()
        req(bound(b,x) and b==raw(p),"log_export_matches_actual_zip:"+p)
        total_chunks+=len(seq)
    req(len(metadata)==202 and log_records==545,"exact_202_export_files_and_545_records")
    # Write a small scope-correct result and complete independently checked manifests.
    REPORT.update(status="INDEPENDENT_ORIGINAL_ROW727_AUTHENTICATED",run_id=49251444694,job_id=151522256000,artifact_id=16734491792,control_commit=HEAD,original_claim_commit=CLAIM,source_commit=None,generated_sources_status=source["generated_sources_status"],zip=zi,zip_entries=365,expanded_bytes=22014901,external_source_bindings=13,manifest_modules=34,compiled_modules=35,proof_commands=71,strict_compiles=35,native_target_replays=35,version_commands=1,bootstrap_commands=3,untrusted_generation_commands=5,axiom_reports=51,full_cursors=29,full_pending_items=sum(len(c[0]) for c in cursors),checked_segments=28,segment_fuel=32,total_fuel_slots=896,encoded_instructions=879,consumed_operations=None,consumed_operation_count_note="Not measured. The original metadata exact_actions names encoded instructions; advance stops early when pending work is empty.",literal_contracts=sig,original_guards=4,actual_objects_hashed=35,resource_samples=samples_count,max_sampled_group_rss_bytes=peak,proof_result=identity(raw("proof/result.json")),job_log=identity(log),export_files=len(metadata),export_chunks=total_chunks,export_records=log_records,existing_official_runtime_byte_comparison=local_runtime,registered_H3_proved=False,stock_checker_verdict=None,upstream_publication=None,source_attachment_recommendation="Only attach the byte-identical original emitted source-new files, retaining original1754 namespace, credits and source_commit:null in historical receipts.",checks_passed=len(CHECKS))
    save("independent-artifact-inventory.json",{"zip":zi,"entries":inventory})
    save("independent-command-summary.json",{"commands":command_summaries})
    save("independent-source-bindings.json",{"sources":source["sources"],"original_inputs":source["inputs"],"audit":result["axiom_audit_source"],"objects":result["objects"],"external_bindings":B["external_sources"]})
    save("independent-result.json",REPORT)
    print(json.dumps(REPORT,sort_keys=True))
except BaseException as e:
    REPORT.update(error_type=type(e).__name__,error=str(e),checks_passed=len(CHECKS),last_checks=CHECKS[-12:])
    save("independent-result.json",REPORT)
    print(json.dumps(REPORT,sort_keys=True))
    raise
