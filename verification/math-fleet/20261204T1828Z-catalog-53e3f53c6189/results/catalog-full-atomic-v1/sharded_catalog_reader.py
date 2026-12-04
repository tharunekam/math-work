#!/usr/bin/env python3
"""Verify the complete named sharded RUP audit without executing Lean or its runner."""
from __future__ import annotations
import argparse,hashlib,importlib.util,io,json,math,re,stat,sys,zipfile
from pathlib import Path,PurePosixPath
BASE_SHA="00690347f1392cf479d2a7fda6a7b6726f3cf8b47ef60814100d761604bedb21"
BASE_PATH=Path(__file__).resolve().with_name("mixed_reuse_reader.py")
if not BASE_PATH.is_file() or hashlib.sha256(BASE_PATH.read_bytes()).hexdigest()!=BASE_SHA:
    raise ValueError("Pinned independent base reader is missing or changed")
spec=importlib.util.spec_from_file_location("verified_mixed_reader",BASE_PATH)
B=importlib.util.module_from_spec(spec);spec.loader.exec_module(B)
require,sha,json_load=B.require,B.sha,B.json_load
ALLOWED,AUDIT=B.ALLOWED,B.AUDIT
parse_messages,axiom_reports,audit_source,utc_epoch=B.parse_messages,B.axiom_reports,B.audit_source,B.utc_epoch
REQUEST_SHA="ff6115b73aecc11ddd6252a13bbcc3db92a7c4c0572f5225687a04e38acd036e"
PROFILE={"scope":"full_sharded_refutation","manifest_sha256":"7a2eb5ed80cfdf1c32035720e8fa06cc88183332f70c5012b8785472aeaaa345",
 "driver":"run_full_atomic.py","driver_key":"atomic_driver_sha256","generator":"build_atomic_certificate.py",
 "generator_key":"atomic_generator_sha256","post_key":"atomic_driver_unchanged",
 "workflow_path":".github/workflows/c3333-catalog-full-atomic.yml",
 "workflow_name":"C3333 complete atomic catalog refutation","modules":87,"reports":19927,"fresh":79}
B.PROFILES[REQUEST_SHA]=PROFILE

def checked_descriptor(table,descriptor,path):
    require(descriptor["path"]==path and path in table and
        descriptor["bytes"]==table[path]["bytes"] and descriptor["sha256"]==table[path]["sha256"],
        "Artifact descriptor differs: "+path)

def final_scope(modules,selected=None):
    selected={m["name"] for m in modules} if selected is None else set(selected)
    scope=[]
    for m in modules:
        if m["name"] not in selected:continue
        value=dict(m)
        if m["name"].startswith("CatalogAtomicGroup"):value["declarations"]=[m["declarations"][-1]]
        scope.append(value)
    return scope

def verify_artifact_bytes(raw_zip,artifact_metadata,receipt_bytes,receipt,request,profile,
                          run,job,packet,static_files,prior,prior_table,prior_rows):
    artifacts=artifact_metadata["artifacts"]
    require(len(artifacts)==1,"Expected one exact workflow artifact")
    artifact=artifacts[0]
    require(0<len(raw_zip)<=256_000_000 and len(raw_zip)==artifact["size_in_bytes"],
            "Artifact archive size differs or exceeds bound")
    require(artifact["digest"]=="sha256:"+sha(raw_zip),"Artifact digest differs")
    expected_name=Path(profile["workflow_path"]).stem+"-"+run["head_sha"]+"-"+str(run["run_attempt"])
    require(artifact["name"]==expected_name,"Artifact name differs")
    origin=artifact["workflow_run"]
    require(origin["id"]==run["id"] and origin["head_sha"]==run["head_sha"]==receipt["evidence_commit"]
        and origin["head_branch"]==run["head_branch"],"Artifact belongs to another run")
    require(artifact.get("expired") is False,"Artifact is expired")
    members=[];checks={};prior_evidence=[]
    with zipfile.ZipFile(io.BytesIO(raw_zip)) as z:
        infos=z.infolist()
        require(len(infos)<=request["resource_policy"]["maximum_artifact_members"] and sum(i.file_size for i in infos)<=request["resource_policy"]["maximum_artifact_expanded_bytes"],
                "Artifact member or expanded-size limit exceeded")
        seen=set()
        for info in infos:
            p=PurePosixPath(info.filename)
            require(bool(info.filename) and not p.is_absolute() and ".." not in p.parts
                and "\\" not in info.filename and not info.is_dir() and info.filename not in seen
                and not stat.S_ISLNK(info.external_attr>>16),"Unsafe or duplicate artifact member")
            require(info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),"Unexpected ZIP codec")
            seen.add(info.filename);h=hashlib.sha256();size=0
            with z.open(info) as stream:
                for block in iter(lambda:stream.read(1048576),b""):size+=len(block);h.update(block)
            require(size==info.file_size,"Artifact member length differs")
            members.append({"path":info.filename,"bytes":size,"sha256":h.hexdigest()})
        table={m["path"]:m for m in members}
        def small(name):
            require(name in table and table[name]["bytes"]<=2_000_000,"Missing or oversized small evidence: "+name)
            return z.read(name)
        def obj(name):return json_load(small(name))
        def member_hash(name,digest,length=None):
            require(name in table and table[name]["sha256"]==digest
                and (length is None or table[name]["bytes"]==length),"Artifact member identity differs: "+name)
        require(small("research-helper-receipt.json")==receipt_bytes and
            small("final-receipt.stdout.log")==receipt_bytes,"Console receipt differs from artifact")
        before_name="research-helper-receipt.before-finalizer.json"
        before_present=before_name in table
        changed=[]
        if before_present:
            before=obj(before_name)
            changed=sorted(k for k in set(before)|set(receipt) if before.get(k)!=receipt.get(k))
            require(set(changed)<={"created_utc"},"Finalizer changed receipt semantics")
        # Missing pre-finalizer output is retained as a diagnostic fact. The final
        # exact receipt still requires all acceptance evidence below.
        for name in ("helper-request.json","source-provenance.json","run_hosted.py","run_hosted.sh",
                     "build_certificate.py",profile["driver"],profile["generator"],"fetch_previous.py"):
            identity=static_files[name]
            member_hash(name,identity["sha256"],identity["bytes"])
            require(small(name)==(packet/name).read_bytes(),"Copied source bytes differ: "+name)
        member_hash("generated-manifest.json",request["generation"]["manifest_sha256"],request["generation"]["manifest_bytes"])
        generated=obj("generated-manifest.json")
        require(generated["ordered_modules"]==[m["name"] for m in request["modules"]]
            and generated["groups"]==request["proof_groups"]
            and generated["required_reports"]==[n for m in request["modules"] for n in m["declarations"]][8:],
            "Generated trace/source inventory differs")
        generation=request["generation"]
        member_hash("catalog-certificate-source.tar.gz",generation["archive_sha256"],generation["archive_bytes"])
        for m in request["modules"]:member_hash("source/"+m["name"]+".lean",m["sha256"],m["bytes"])
        member_hash("pinned-statement.lean",request["pins"]["statement_sha256"])
        member_hash("lake-manifest.json",request["pins"]["manifest_sha256"])
        manifest=obj("lake-manifest.json")
        heads={p["name"]:p["rev"] for p in manifest["packages"]}
        require(len(heads)==len(manifest["packages"])==9,"Dependency inventory changed")
        observed={}
        for line in small("dependency-heads.tsv").decode().splitlines():
            pair=line.split("\t")
            require(len(pair)==2 and pair[0] not in observed,"Malformed dependency HEAD record")
            observed[pair[0]]=pair[1]
        ledger=obj("compile-ledger.json")
        descriptor=receipt["compile_ledger_file"]
        require(descriptor["path"]=="compile-ledger.json","Wrong compile ledger path")
        member_hash(descriptor["path"],descriptor["sha256"],descriptor["bytes"])
        require(observed==heads==ledger["dependency_heads"] and heads["mathlib"]==request["pins"]["mathlib_commit"],
                "Dependency HEADs differ")
        version="Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "+request["pins"]["lean_commit"]+", Release)"
        require(small("lean-version.txt").decode().strip()==ledger["lean_version"]==version,
                "Lean release/version differs")
        archive_hash=small("lean-archive.sha256").decode().split()
        require(len(archive_hash)==2 and archive_hash[0]==request["pins"]["lean_archive_sha256"],
                "Lean archive checksum differs")
        require(int(small("actual-compiler-budget-seconds.txt").decode().strip())==
            ledger["absolute_compile_budget_seconds"],"Compiler budget differs")
        validation=obj("source-validation.json");post=obj("post-validation.json")
        for filename,key in (("run_hosted.py","driver_sha256"),("run_hosted.sh","shell_sha256"),
                             (profile["driver"],profile["driver_key"]),
                             (profile["generator"],profile["generator_key"]),("fetch_previous.py","fetcher_sha256")):
            require(validation[key]==static_files[filename]["sha256"],"Runner source binding differs: "+key)
        require(validation["request_sha256"]==profile["request_sha256"] and validation["pins"]==request["pins"]
            and validation["evidence_commit"]==run["head_sha"],"Source validation identity differs")
        require(validation["source_pins_passed"] is True and validation["helper_source_policy_passed"] is True
            and validation["module_count"]==profile["modules"] and validation["theorem_count"]==profile["reports"]
            and validation["packet_kind"]==request["packet_kind"] and validation["packet_revision"]==request["packet_revision"],
            "Source-validation contract differs")
        require(validation["official_checker_sources_modified"] is False and validation["official_checker_run"] is False
            and validation["canonical_statement_unmodified"] is True
            and validation["statement_imported_by_probe_modules"] is False,
            "Source-validation scope differs")
        require(post["all_inputs_unchanged"] is True and post["inherited_objects_unchanged"] is True
            and post[profile["post_key"]] is True and post["official_checker_run"] is False
            and post["official_checker_sources_modified"] is False and post["official_checked"] is False,
            "Post-validation failed")
        member_hash("formal-original-lakefile.toml",validation["formal_lakefile_before_sha256"])
        staging=b'\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
        require(sha(small("formal-original-lakefile.toml")+staging)==validation["formal_lakefile_staged_sha256"],
                "Staged lakefile binding differs")
        copied=("research-helper-receipt.json","compile-ledger.json","source-validation.json",
                "post-validation.json","helper-request.json","run_hosted.py","run_hosted.sh",
                "dependency-heads.tsv","lean-version.txt",AUDIT+".lean",AUDIT+".jsonl",AUDIT+".stderr.log")
        expected_copied={"inherited-evidence/"+n for n in copied}|{"inherited-evidence/artifact-integrity.json"}
        require({n for n in table if n.startswith("inherited-evidence/")}==expected_copied,
                "Inherited evidence inventory differs")
        for name in copied:
            identity=prior_table[name]
            member_hash("inherited-evidence/"+name,identity["sha256"],identity["bytes"]);prior_evidence.append(name)
        member_hash("inherited-evidence/artifact-integrity.json",request["reuse"]["reference_integrity_sha256"])
        require(obj("inherited-evidence/research-helper-receipt.json")==prior,"Copied prior receipt differs")
        old_validation=obj("inherited-evidence/source-validation.json")
        require(post["canonical_bindings_after"]==validation["canonical_bindings_before"]==
                old_validation["canonical_bindings_before"],"Canonical source bindings differ")
        old_reports,old_duplicates,old_errors=axiom_reports(small("inherited-evidence/"+AUDIT+".jsonl"))
        require(old_reports==prior["axioms"] and not old_duplicates and not old_errors,
                "Independent inherited audit readback differs")
        reuse=request["reuse"]
        expected_reuse={"status":"reused_verified","run_id":reuse["run_id"],"job_id":reuse["job_id"],
            "artifact_id":reuse["artifact_id"],"evidence_commit":reuse["evidence_commit"],
            "receipt_sha256":reuse["receipt_sha256"],"zip_sha256":reuse["zip_sha256"],
            "verified_file_count":75,"module_names":reuse["module_names"],
            "fresh_kernel_compilation_performed":False,"official_checked":False}
        require(obj("reuse-validation.json")==ledger["inherited_validation"]==expected_reuse,
                "Inherited validation binding differs")
        downloaded=obj("reuse-download.json")
        for key,value in {"status":"reused_verified","artifact_id":reuse["artifact_id"],"run_id":reuse["run_id"],
            "evidence_commit":reuse["evidence_commit"],"zip_bytes":reuse["zip_bytes"],"zip_sha256":reuse["zip_sha256"],
            "reference_sha256":reuse["reference_integrity_sha256"],"verified_file_count":75,
            "all_member_bytes_verified":True,"temporary_storage_credentials_forwarded":False,
            "fresh_kernel_compilation_performed":False,"official_checked":False}.items():
            require(downloaded.get(key)==value,"Inherited download binding differs: "+key)
        member_hash("calibration-receipt.json",request["calibration_evidence"]["receipt_sha256"],request["calibration_evidence"]["receipt_bytes"])
        require(small("calibration-receipt.json")==(packet/"reference/passed-atomic-pilot-receipt.json").read_bytes(),"Calibration receipt differs")
        modules={m["name"]:m for m in request["modules"]}
        groups={g["module"]:g for g in request["proof_groups"]}
        group_auditor={n:"CatalogAtomicAudit%03d"%g["number"] for n,g in groups.items()}
        rows=ledger["modules"];audit_rows=ledger["group_audits"];shard_indices=ledger["shards"]
        require([r["module"] for r in rows]==list(modules),"Proof-module inventory differs")
        require([r["module"] for r in audit_rows]==list(group_auditor.values()),"Group-audit inventory differs")
        require([r["module"] for r in shard_indices]==list(groups),"Shard receipt inventory differs")
        by_row={r["module"]:r for r in rows};by_audit={r["module"]:r for r in audit_rows}
        by_shard={r["module"]:r for r in shard_indices}
        require(ledger["audit"]["module"]==AUDIT,"Final audit identity differs")
        all_rows=rows+audit_rows+[ledger["audit"]]
        require(len({r["module"] for r in all_rows})==166,"Duplicate compiler record/module name")
        expected_build=set();fresh_passed=[];reused=[];failed=[];skipped=[]
        good={}
        for row in all_rows:
            name=row["module"]
            is_proof=name in modules
            source="source/"+name+".lean" if is_proof else name+".lean"
            expected_source=modules[name]["sha256"] if is_proof else row["source_sha256"]
            member_hash(source,expected_source)
            require(row["source_sha256"]==expected_source,"Compiler source record differs")
            member_hash(name+".jsonl",row["stdout_sha256"]);member_hash(name+".stderr.log",row["stderr_sha256"])
            require(obj("records/"+name+".json")==row,"Saved compiler record differs from ledger")
            binary="build/"+name+".olean"
            passed=row.get("kernel_compile_success") is True
            good[name]=passed
            if passed:
                member_hash(binary,row["olean_sha256"]);expected_build.add(binary)
                if name in reuse["module_names"]:
                    require(B.row_success(row,modules[name],prior_rows[name],reuse),"Reused record differs")
                    for path in (source,name+".jsonl",name+".stderr.log",binary):
                        identity=prior_table[path];member_hash(path,identity["sha256"],identity["bytes"])
                    reused.append(name)
                else:
                    require(B.audit_row_success(row,expected_source),"Fresh compiler did not succeed")
                    fresh_passed.append(name)
            else:
                require(binary not in table and "olean_sha256" not in row,"Failed compiler has accepted object")
                (skipped if row.get("scheduler_action")=="skip" else failed).append(name)
                if "unaccepted_object_sha256" in row:
                    member_hash(name+".unaccepted.olean",row["unaccepted_object_sha256"])
            for key in ("runner_error_file","preserved_previous_record"):
                if key in row:checked_descriptor(table,row[key],row[key]["path"])
            if row.get("scheduler_action")=="compile":
                lean="/home/runner/work/_temp/c3333-independent-lean-%s-%s/lean-4.33.1-linux/bin/lean"%(run["id"],run["run_attempt"])
                source_path="/packet/derived/"+name+".lean" if is_proof else "/out/"+name+".lean"
                require(row["command"]==[lean,"-j1","--json","-DautoImplicit=false","-DmaxHeartbeats=1000000",
                    "-DmaxRecDepth=4096","-o","/out/build/"+name+".olean",source_path],"Compiler command differs")
                messages=parse_messages(small(name+".jsonl"))
                require([m for m in messages if m.get("severity")=="error"]==row["compiler_errors"]
                    and row["json_parse_error_lines"]==[],"Compiler diagnostic readback differs")
        require({n for n in table if n.startswith("build/")}==expected_build,"Accepted object inventory differs")
        inherited_names=[n for m in request["modules"][:8] for n in m["declarations"]]
        required_names=[n for m in request["modules"] for n in m["declarations"]]
        required_set=set(required_names)
        require(len(required_names)==len(required_set)==19927,"Required name inventory differs")
        inventory=("\n".join(required_names)+"\n").encode()
        require(small("required-declarations.txt")==inventory and
            sha(inventory)==request["audit_policy"]["required_declaration_inventory_sha256"],
            "Canonical declared-name inventory differs")
        checked_descriptor(table,receipt["declaration_inventory_file"],"required-declarations.txt")
        observed={};valid_groups=[];invalid_groups=[];valid_indices=[];raw_report_count=0
        shard_report_total=0
        for name,group in groups.items():
            m=modules[name];index=by_shard[name]
            path="shard-receipts/"+name+".json"
            checked_descriptor(table,index,path)
            require(index["bytes"]<=request["resource_policy"]["maximum_group_receipt_bytes"],"Oversized shard")
            saved=obj(path);row=by_row[name];auditor=group_auditor[name];audit=by_audit[auditor]
            expected_audit=audit_source([m])
            require(small(auditor+".lean")==expected_audit and audit["source_sha256"]==sha(expected_audit),
                    "Group audit source differs")
            for key,record in (("compiler_record",row),("audit_record",audit)):
                checked_descriptor(table,saved[key],"records/"+record["module"]+".json")
                require(obj(saved[key]["path"])==record,"Shard record differs from ledger")
            actual,duplicates,errors=axiom_reports(small(auditor+".jsonl"))
            required=m["declarations"]
            allowed=set(actual)==set(required) and not duplicates and not errors and all(set(a)<=ALLOWED for a in actual.values())
            actual_passed=bool(good[name] and good[auditor] and allowed)
            require(saved["module"]==name and saved["group"]==group
                and saved["required_declarations"]==required and saved["required_report_count"]==len(required)
                and saved["required_name_inventory_sha256"]==sha(("\n".join(required)+"\n").encode())
                and saved["module_source_sha256"]==m["sha256"]
                and saved["module_olean_sha256"]==row.get("olean_sha256"),"Shard source/name/object identity differs")
            require(saved["axioms"]==actual and saved["missing_axiom_reports"]==sorted(set(required)-set(actual))
                and saved["unexpected_axiom_reports"]==sorted(set(actual)-set(required))
                and saved["duplicate_axiom_reports"]==duplicates and saved["audit_json_parse_error_lines"]==[]
                and saved["audit_has_compiler_errors"]==bool(errors)
                and saved["observed_axiom_report_count"]==len(actual),"Shard raw report accounting differs")
            require(saved["kernel_compile_success"] is good[name] and saved["fresh_audit_compile_success"] is good[auditor]
                and saved["axioms_allowed"] is bool(allowed) and saved["group_check_passed"] is actual_passed,
                "Shard acceptance flags differ")
            require(index["module"]==name and index["group_check_passed"] is actual_passed
                and index["required_report_count"]==len(required) and index["observed_report_count"]==len(actual),
                "Shard index differs")
            require(all(saved[k] is False for k in ("official_checked","full_root_accepted","publication_ready")),
                "Shard makes an official acceptance claim")
            if actual_passed:
                valid_groups.append(name);valid_indices.append(index);raw_report_count+=len(actual)
                shard_report_total+=len(actual)
                for declaration,axioms in actual.items():observed.setdefault(declaration,[]).append((name,axioms))
            else:invalid_groups.append(name)
        require(receipt["group_audit_receipts"]==valid_indices,"Final receipt shard bindings differ")
        selected=set(reuse["module_names"])|set(valid_groups)
        root_name=request["root_module"]
        if good[root_name]:
            require(len(valid_groups)==78,"Root compiled without all group audits")
            selected.add(root_name)
        scope=final_scope(request["modules"],selected)
        expected_final_names=[n for m in scope for n in m["declarations"]]
        expected_final_source=audit_source(scope)
        expected_scope="all_final_summaries_and_dependencies" if len(selected)==87 else "successful_groups_and_dependencies_only"
        require(ledger["final_audit_scope"]==expected_scope
            and ledger["final_audit_module_names"]==[m["name"] for m in scope]
            and ledger["final_audit_theorem_names"]==expected_final_names,"Final audit scope differs")
        require(small(AUDIT+".lean")==expected_final_source
            and ledger["audit_source_sha256"]==sha(expected_final_source)
            and ledger["audit"]["source_sha256"]==sha(expected_final_source),"Final audit source differs")
        reports,duplicates,errors=axiom_reports(small(AUDIT+".jsonl"))
        final_ok=bool(good[AUDIT] and set(reports)==set(expected_final_names) and not duplicates and not errors
            and all(set(a)<=ALLOWED for a in reports.values()))
        require(receipt["final_axioms"]==reports and receipt["final_axioms_scope"]==expected_scope
            and receipt["final_audit_report_count"]==len(reports)
            and receipt["final_audit_source_sha256"]==sha(expected_final_source),"Final report map differs")
        checked_descriptor(table,receipt["final_audit_record_file"],"records/"+AUDIT+".json")
        if final_ok:
            raw_report_count+=len(reports)
            for name,axioms in reports.items():observed.setdefault(name,[]).append(("final",axioms))
        unique=set(observed);repeated=sorted(n for n,v in observed.items() if len(v)>1)
        allowed_repeat={modules[n]["declarations"][-1] for n in valid_groups}
        repeat_valid=set(repeated)<=allowed_repeat and all(len(observed[n])==2 for n in repeated)
        complete=bool(len(valid_groups)==78 and final_ok and
            expected_final_names==request["audit_policy"]["final_declarations"] and unique==required_set
            and repeat_valid and len(repeated)==78 and raw_report_count==20005)
        coverage=obj("audit-coverage.json")
        checked_descriptor(table,receipt["complete_audit_coverage_file"],"audit-coverage.json")
        require(ledger["audit_coverage_sha256"]==table["audit-coverage.json"]["sha256"],"Ledger coverage hash differs")
        expected_values={"required_unique_count":19927,"required_inventory_file":"required-declarations.txt",
            "required_inventory_sha256":sha(inventory),"required_inventory_bytes_verified":True,
            "observed_unique_count":len(unique),"observed_raw_report_count":raw_report_count,
            "observed_unique_names":sorted(unique),"missing_names":sorted(required_set-unique),
            "unexpected_names":sorted(unique-required_set),"repeated_names_across_scopes":repeated,
            "repeated_group_summaries_expected":78,"repeat_scope_valid":repeat_valid,"valid_groups":valid_groups,
            "final_audit_passed":final_ok,"final_audit_report_count":len(reports),
            "complete_coverage_passed":complete,"official_checked":False}
        for key,value in expected_values.items():require(coverage.get(key)==value,"Complete coverage readback differs: "+key)
        require([x["module"] for x in coverage["invalid_groups"]]==invalid_groups,"Invalid group coverage differs")
        require(receipt["invalid_group_audits"]==coverage["invalid_groups"],"Final invalid-group list differs")
        require(receipt["complete_audit_coverage_passed"] is complete
            and receipt["observed_unique_axiom_report_count"]==len(unique)
            and receipt["observed_raw_axiom_report_count"]==raw_report_count
            and receipt["missing_declaration_count"]==len(required_set-unique)
            and receipt["unexpected_declaration_count"]==len(unique-required_set)
            and receipt["repeated_group_summary_reports_observed"]==len(repeated)
            and receipt["repeat_scope_valid"] is repeat_valid
            and receipt["successful_group_audits"]==len(valid_groups),"Final coverage totals differ")
        require(ledger["all_required_modules_verified"] is all(good[m] for m in modules)
            and ledger["all_group_audits_verified"] is (len(valid_groups)==78)
            and ledger["complete_audit_coverage_passed"] is complete,"Ledger acceptance flags differ")
        require(obj("pilot-plan.json")==ledger["pilot_plan"]==receipt["pilot_plan"],"Pilot plan binding differs")
        checks.update(resource_gates_sharded(ledger,request))
        helper_exit=int(small("helper.exit").decode().strip());execution_exit=int(small("execution.exit").decode().strip())
        require(helper_exit==receipt["exit_code"],"Helper exit file differs")
        checks.update(all_proof_modules_and_audit_objects_verified=all(good.values()),
            all_78_complete_group_audits=len(valid_groups)==78,
            all_19927_unique_declarations_covered=complete,
            exact_20005_raw_reports_and_78_repeated_summaries=raw_report_count==20005 and len(repeated)==78,
            final_91_report_audit_passed=final_ok and len(reports)==91,
            shell_and_helper_exit_zero=helper_exit==execution_exit==0)
        for flag,value in {"module_count":87,"theorem_count":19927,"new_theorem_count":19915,
            "dependency_theorem_count":12,"inherited_module_count":8,"fresh_module_count":79,
            "group_audit_module_count":78,"final_audit_module_count":1,
            "required_unique_axiom_report_count":19927,"repeated_group_summary_reports_expected":78,
            "required_final_audit_report_count":91}.items():
            require(receipt[flag]==value,"Final declared scope differs: "+flag)
    result={"kind":"independent_complete_sharded_catalog_rup_artifact_review","integrity_passed":True,
        "run_id":run["id"],"job_id":job["id"],"commit":run["head_sha"],"artifact_id":artifact["id"],
        "zip_bytes":len(raw_zip),"zip_sha256":sha(raw_zip),"raw_receipt_bytes":len(receipt_bytes),
        "raw_receipt_sha256":sha(receipt_bytes),"pre_finalizer_snapshot_present":before_present,
        "pre_finalizer_difference_fields":changed,"reused_verified_modules":reused,
        "fresh_compiled_proof_and_audit_modules":fresh_passed,"failed_modules":failed,"skipped_modules":skipped,
        "group_audit_receipts_verified":len(valid_groups),"group_unique_reports":shard_report_total,
        "final_audit_reports":len(reports),"observed_unique_declarations":len(unique),
        "observed_raw_reports":raw_report_count,"repeated_group_summaries":len(repeated),
        "inherited_raw_audit_reports":len(old_reports),"acceptance_gates":checks,
        "all_acceptance_gates_passed":all(checks.values()),"files":members,
        "fresh_checker_executed_by_reader":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    return result

def resource_gates_sharded(ledger,request):
    policy=request["resource_policy"];groups={g["module"]:g for g in request["proof_groups"]}
    rows={r["module"]:r for r in ledger["modules"]}
    audits={r["module"]:r for r in ledger["group_audits"]}
    all_rows=list(rows.values())+list(audits.values())+[ledger["audit"]]
    fresh=[r for r in all_rows if r.get("scheduler_action")=="compile"]
    pilot_name=request["pilot_group"];pilot=rows[pilot_name]
    pilot_audit=audits["CatalogAtomicAudit%03d"%groups[pilot_name]["number"]]
    plan=ledger["pilot_plan"];budget=ledger["absolute_compile_budget_seconds"]
    gates={"compiler_budget_and_phase_reserves_exact":240<budget<=3000
        and ledger["configured_max_compile_budget_seconds"]==3000
        and ledger["audit_reserve_seconds"]==120 and ledger["assembly_reserve_seconds"]==120
        and ledger["per_group_audit_seconds"]==15 and ledger["parallel_proof_groups"]==2,
        "process_rss_guard_exact":ledger["process_rss_abort_kib"]==policy["process_rss_abort_kib"]==2600000,
        "all_successful_compilers_have_bounded_measured_rss":True,
        "all_fresh_compiler_deadlines_bounded":True,"no_successful_compile_has_new_oom":True}
    events=[]
    for row in fresh:
        cap=row["configured_cap_seconds"];timeout=row["timeout_seconds"];elapsed=row["elapsed_seconds"]
        start=utc_epoch(row["started_utc"]);end=start+elapsed
        events.extend([(start,1),(end,-1)])
        gates["all_fresh_compiler_deadlines_bounded"] &= (
            0<timeout<=cap and 0<=elapsed<=timeout+2.5
            and abs(utc_epoch(row["deadline_utc"])-start-timeout)<1
            and row["process_rss_abort_kib"]==2600000)
        if row["kernel_compile_success"] is True:
            gates["all_successful_compilers_have_bounded_measured_rss"] &= (
                isinstance(row.get("peak_rss_kib"),int) and 0<row["peak_rss_kib"]<=2600000)
            before,after=B.event_counts(row["cgroup_memory_events_before"]),B.event_counts(row["cgroup_memory_events_after"])
            gates["no_successful_compile_has_new_oom"] &= bool(before and after and
                all(after.get(k,0)==before.get(k,0) for k in ("oom","oom_kill","oom_group_kill")))
    active=maximum=0
    for _,change in sorted(events,key=lambda x:(x[0],x[1])):
        active+=change;maximum=max(maximum,active)
    gates["at_most_two_observed_lean_processes"]=maximum<=2
    measured=all(r.get("kernel_compile_success") is True and isinstance(r.get("peak_rss_kib"),int)
        and r["peak_rss_kib"]<=2200000 for r in (pilot,pilot_audit))
    elapsed=pilot.get("elapsed_seconds")
    if not isinstance(elapsed,(int,float)) or elapsed<=0:elapsed=180
    computed={name:max(10,math.ceil(3+1.35*elapsed*g["hints"]/35674))
        for name,g in groups.items() if name!=pilot_name}
    actual_caps={n:min(180,c) for n,c in computed.items()}
    workloads=[c+15 for c in actual_caps.values()]
    bound=(sum(workloads)+max(workloads))/2
    gates["pilot_and_complete_audit_resource_measurements_passed"]=measured
    gates["pilot_caps_exact"]=pilot.get("configured_cap_seconds")==180 and pilot_audit.get("configured_cap_seconds")==15
    gates["calibrated_caps_and_parallel_bound_reproduced"]=(
        plan.get("actual_group_caps_seconds")==actual_caps and all(c<=180 for c in computed.values())
        and plan.get("conservative_parallel_cap_bound_seconds")==bound
        and plan.get("available_group_seconds",0)>=bound
        and plan.get("accepted") is True and plan.get("parallelism")==2
        and plan.get("pilot_group")==pilot_name and plan.get("pilot_hints")==35674
        and plan.get("pilot_elapsed_seconds")==pilot.get("elapsed_seconds")
        and plan.get("pilot_peak_rss_kib")==pilot.get("peak_rss_kib")
        and plan.get("pilot_audit_elapsed_seconds")==pilot_audit.get("elapsed_seconds")
        and plan.get("pilot_audit_peak_rss_kib")==pilot_audit.get("peak_rss_kib")
        and plan.get("calibration_factor")==1.35 and plan.get("per_group_audit_cap_seconds")==15
        and plan.get("estimate_only") is True and plan.get("kernel_result_inferred_from_timing") is False)
    def precedes(first,second):
        return bool(first.get("started_utc") and second.get("started_utc")
            and utc_epoch(second["started_utc"])+0.05>=utc_epoch(first["started_utc"])+first["elapsed_seconds"])
    gates["all_group_audits_follow_compilation"]=all(precedes(rows[n],audits["CatalogAtomicAudit%03d"%g["number"]])
        for n,g in groups.items())
    gates["remaining_groups_follow_measured_pilot_audit"]=all(precedes(pilot_audit,rows[n])
        for n in groups if n!=pilot_name)
    gates["all_group_and_audit_caps_exact"]=all(
        rows[n].get("configured_cap_seconds")== (180 if n==pilot_name else actual_caps[n])
        and audits["CatalogAtomicAudit%03d"%g["number"]].get("configured_cap_seconds")==15 for n,g in groups.items())
    root=rows[request["root_module"]];final=ledger["audit"]
    gates["root_after_all_group_audits"]=all(precedes(a,root) for a in audits.values())
    gates["final_audit_after_root_and_reserved_caps"]=precedes(root,final) \
        and root.get("configured_cap_seconds")==120 and final.get("configured_cap_seconds")==120
    gates["whole_compiler_ledger_within_deadline"]=(
        utc_epoch(ledger["finished_utc"])-utc_epoch(ledger["started_utc"])<=budget+3)
    return gates

def receipt_gates(receipt,request,run,job,commit,finalizer):
    fields={"module_count":87,"theorem_count":19927,"new_theorem_count":19915,
        "dependency_theorem_count":12,"inherited_module_count":8,"fresh_module_count":79,
        "group_audit_module_count":78,"final_audit_module_count":1}
    return {
      "exact_receipt_request_and_source_commit":receipt.get("request_sha256")==REQUEST_SHA
          and receipt.get("evidence_commit")==commit and receipt.get("pins")==request["pins"]
          and receipt.get("source_sha256")=={m["name"]:m["sha256"] for m in request["modules"]},
      "exact_declared_scope_and_schema":receipt.get("receipt_schema")=="complete_sharded_catalog_refutation_audits_v1"
          and receipt.get("packet_kind")==request["packet_kind"] and receipt.get("packet_revision")==1
          and all(receipt.get(k)==v for k,v in fields.items())
          and receipt.get("inherited_modules_are_fresh_compilations") is False,
      "research_scope_without_official_target_claim":receipt.get("research_helpers_only") is True
          and all(receipt.get(k) is False for k in
            ("official_checked","official_tools_check_sh_run","full_root_accepted","publication_ready")),
      "actual_run_job_and_finalizer_success":run["conclusion"]==job["conclusion"]=="success" and finalizer==0,
      "actual_helper_exit_zero":receipt.get("exit_code")==0,
      "all_self_reported_kernel_pin_and_coverage_gates_passed":all(receipt.get(k) is True for k in
          ("helper_check_passed","kernel_compile_success","all_compiled_output_files_verified",
           "pinned_inputs_verified","axioms_allowed","complete_audit_coverage_passed")),
      "complete_refutation_statement_and_trace_count":receipt.get("concrete_catalog_refutation_kernel_checked") is True
          and receipt.get("checked_positive_additions")==19836 and receipt.get("checked_group_count")==78
          and receipt.get("full_catalog_statement")==
            "Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519",
      "complete_named_report_totals":receipt.get("required_unique_axiom_report_count")==19927
          and receipt.get("observed_unique_axiom_report_count")==19927
          and receipt.get("observed_raw_axiom_report_count")==20005
          and receipt.get("missing_declaration_count")==receipt.get("unexpected_declaration_count")==0
          and receipt.get("successful_group_audits")==78 and receipt.get("invalid_group_audits")==[]
          and receipt.get("repeated_group_summary_reports_observed")==78
          and receipt.get("repeat_scope_valid") is True and receipt.get("final_audit_report_count")==91,
      "reuse_origin_exact":receipt.get("reuse_specification")==request["reuse"],
    }

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("logs","packet","packet-manifest","run","job","identity","commit","output"):
        p.add_argument("--"+name,required=True)
    p.add_argument("--artifacts");p.add_argument("--zip",dest="zip_path")
    a=p.parse_args()
    output=Path(a.output);require(not output.is_symlink(),"Output-directory symlink prohibited")
    output.mkdir(parents=True,exist_ok=True)
    logs=Path(a.logs).read_bytes();raw,receipt,finalizer=B.recover(logs)
    B.save_exact(output/"research-helper-receipt.json",raw)
    result={"kind":"independent_complete_sharded_catalog_rup_readback","passed":False,
        "receipt_readback_passed":False,"artifact_integrity_checked":False,
        "raw_receipt_bytes":len(raw),"raw_receipt_sha256":sha(raw),"logs_sha256":sha(logs),
        "finalizer_exit":finalizer,"commit":a.commit,"base_reader_sha256":BASE_SHA,
        "reader_source_sha256":sha(Path(__file__).read_bytes()),"official_checked":False,
        "full_root_accepted":False,"publication_ready":False,"fresh_checker_executed_by_reader":False}
    try:
        packet=Path(a.packet);request_bytes=(packet/"helper-request.json").read_bytes()
        require(sha(request_bytes)==REQUEST_SHA,"Unsupported full-trace request")
        manifest_bytes=Path(a.packet_manifest).read_bytes()
        request,profile,files=B.frozen_packet(packet,manifest_bytes,request_bytes)
        run=json_load(Path(a.run).read_bytes());job=json_load(Path(a.job).read_bytes())
        expected=json_load(Path(a.identity).read_bytes())
        B.metadata(run,job,expected,profile,a.commit)
        prior,prior_table,prior_rows=B.inherited_references(packet,request)
        gates=receipt_gates(receipt,request,run,job,a.commit,finalizer)
        result.update(run_id=run["id"],job_id=job["id"],run_url=run["html_url"],job_url=job["html_url"],
            request_sha256=sha(request_bytes),packet_manifest_sha256=sha(manifest_bytes),
            receipt_gates=gates,receipt_readback_passed=all(gates.values()),
            failed_receipt_gates=[k for k,v in gates.items() if not v])
        require(bool(a.artifacts)==bool(a.zip_path),"Supply metadata and ZIP together")
        if a.artifacts:
            artifact_metadata=json_load(Path(a.artifacts).read_bytes())
            if a.zip_path=="-":zip_bytes=sys.stdin.buffer.read(256_000_001)
            else:
                path=Path(a.zip_path);require(path.stat().st_size<=256_000_000,"ZIP exceeds compressed bound")
                zip_bytes=path.read_bytes()
            artifact=verify_artifact_bytes(zip_bytes,artifact_metadata,raw,receipt,request,profile,
                run,job,packet,files,prior,prior_table,prior_rows)
            B.save_exact(output/"artifact-integrity.json",(json.dumps(artifact,indent=2)+"\n").encode())
            result.update(artifact_integrity_checked=True,artifact_integrity_passed=artifact["integrity_passed"],
                artifact_acceptance_gates=artifact["acceptance_gates"],
                artifact_acceptance_gates_passed=artifact["all_acceptance_gates_passed"],
                failed_artifact_gates=[k for k,v in artifact["acceptance_gates"].items() if not v],
                artifact_id=artifact["artifact_id"],zip_sha256=artifact["zip_sha256"])
            result["passed"]=bool(all(gates.values()) and artifact["integrity_passed"] and artifact["all_acceptance_gates_passed"])
        else:result.update(artifact_not_supplied=True,acceptance_requires_artifact=True)
    except (ValueError,TypeError,KeyError,AttributeError,OSError,zipfile.BadZipFile) as exc:
        result.update(validation_error=str(exc),passed=False)
    result["concrete_catalog_refutation_independently_verified"]=result["passed"]
    B.save_exact(output/"receipt-readback.json",(json.dumps(result,indent=2)+"\n").encode())
    print(json.dumps(result,indent=2));return 0 if result["passed"] else 1

if __name__=="__main__":raise SystemExit(main())
