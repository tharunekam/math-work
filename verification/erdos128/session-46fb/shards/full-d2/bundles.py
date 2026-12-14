#!/usr/bin/env python3
"""Authenticate strict D2 full-d2 shard receipts and same-run object imports.

Adapted from accepted D1 bundles.py blob60e564109bf11c74dbc547036e8db8fef0708890.
The updated proof authenticator matches the unchanged session46fb strict runner,
including JSON position-bound axiom reports and before/after runtime snapshots.
An accepted shard is conditional. The final literal gate states the original D2
donor and rows1/4; no registered Erdos128 or H2 stock verdict is inferred.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
HARNESS = HERE.parent.parent / "harness"
sys.path.insert(0, str(HARNESS))
from common import binding, require_binding, write_json
from schema import validate_request as validate_support_request, originals, borrowed_dependencies, source_gate
from run import axiom_reports

PREFIX = "verification/erdos128/session-46fb"
CONTROL = PREFIX + "/shards/full-d2"
RESERVED = {"E128Expected46fb", "E128AxiomAudit46fb"}
ORIGINAL = {"Interpolation", "W160Mask", "SupportLift", "VegaDonors"}
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
BIND_KEYS = ("bytes", "sha256", "git_blob")
DIAGNOSTIC = re.compile(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.")
LEAVES, GROUPS, SHARDS = 1272, 40, 24
SEED = []
DOMAIN_BINDING = "6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944"
LEAF_SUFFIXES = ("rows_match", "betas_match", "system_match", "literal_checked", "checked", "sound")
COMMON_OWN = ["E128Session46fb." + x for x in ("Reflection","D2Domain","D2Assemble","D2FullCommon")]
LEAF_MODULES = [f"E128Session46fb.D2FullLeaf{i:04d}" for i in range(LEAVES)]
NEW_MODULES = [f"E128Session46fb.D2FullGroup{i:04d}" for i in range(GROUPS)] + ["E128Session46fb.D2FullRoot", "E128Session46fb.TwoRows", "E128Session46fb.D2FullResult"]
FINAL_CONTRACT_NAMES = ["E128Expected46fb." + x for x in
    ("literal_core_mask","exact_donor","exact_registered_donor","exact_rows","exact_transfer")]
HARNESS_FILES = ("common.py","pins.json","originals.json","compact14.json","schema.py","contracts.py","prepare.py","run.py","freeze.py","remote_publish.py")
WORKFLOW = ".github/workflows/erdos128-d2-full-session-46fb.yml"
COMMON_THEOREMS = ["E128Session46fb.Reflection.rho_involutive","E128Session46fb.Reflection.rho_edges","E128Session46fb.Reflection.rho_selected","E128Session46fb.Reflection.rho_occupied","E128Session46fb.Reflection.rho_zero","E128Session46fb.Reflection.rho_five","E128Session46fb.Reflection.sum_rho","E128Session46fb.Reflection.heavy_rho","E128Session46fb.Reflection.imageRegion_rho","E128Session46fb.Reflection.independent_bound_rho","E128Session46fb.Reflection.edge_rho","E128Session46fb.Reflection.sparse_of_oriented","E128Session46fb.D2Domain.graphAdj_symm","E128Session46fb.D2Domain.graphAdj_diag","E128Session46fb.D2Domain.energy_eq_original","E128Session46fb.D2Domain.independentSet_independent","E128Session46fb.D2Domain.lin_boolIndicator","E128Session46fb.D2Domain.heavyRow_lin","E128Session46fb.D2Domain.orientationRow_lin","E128Session46fb.D2Domain.independentSystem_holds","E128Session46fb.D2Domain.baseSystem_holds","E128Session46fb.D2Domain.sparse_oriented_of_checked_tree","E128Session46fb.D2Domain.sparse_of_checked_tree","E128Session46fb.D2Domain.sparse_oriented_of_core","E128Session46fb.D2Domain.sparse_of_core","E128Session46fb.D2Assemble.system_ext","E128Session46fb.D2Assemble.split_sound","E128Session46fb.D2FullCommon.adjacency_match"]


def fail(message):
    raise ValueError(message)


def require(condition, message):
    if not condition:
        fail(message)


def byte_binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def bound(value):
    return {key: value[key] for key in BIND_KEYS}


def read_json(path):
    return json.loads(Path(path).read_bytes())


def safe_path(value):
    require(isinstance(value, str) and value and "\\" not in value and ":" not in value,
            "Invalid relative path")
    p = PurePosixPath(value)
    require(not p.is_absolute() and all(x not in ("", ".", "..") for x in value.split("/")),
            "Non-canonical or escaping path")
    return p


def file_at(root, value):
    root = Path(root).resolve()
    p = safe_path(value)
    dest = root.joinpath(*p.parts)
    current = root
    for part in p.parts:
        current = current / part
        require(not current.is_symlink(), "Symlink in evidence or object path")
    require(dest.is_file() and dest.resolve().is_relative_to(root), "Missing or escaping file")
    return dest


def all_files(root):
    root = Path(root).resolve()
    found = []
    for p in sorted(root.rglob("*")):
        require(not p.is_symlink(), "Symlink in artifact")
        if p.is_file():
            found.append(p.relative_to(root).as_posix())
        else:
            require(p.is_dir(), "Special file in artifact")
    return found


def empty_directory(path):
    p = Path(path).resolve()
    p.mkdir(parents=True, exist_ok=True)
    require(not any(p.iterdir()), "Output directory must be empty")
    return p


def module_path(name, suffix=".olean"):
    return module_name(name).replace(".", "/") + suffix


def github_identity():
    result = {"run_id": os.environ.get("GITHUB_RUN_ID", ""),
              "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT", ""),
              "control_commit": os.environ.get("GITHUB_SHA", ""),
              "workspace": os.environ.get("GITHUB_WORKSPACE", "")}
    require(re.fullmatch(r"[0-9]+", result["run_id"]), "Missing GitHub run identity")
    require(re.fullmatch(r"[0-9]+", result["run_attempt"]), "Missing GitHub attempt identity")
    require(re.fullmatch(r"[a-f0-9]{40}", result["control_commit"]), "Missing control commit")
    require(Path(result["workspace"]).is_absolute() and "\n" not in result["workspace"] and
            str(Path(result["workspace"]).resolve()) == result["workspace"], "Invalid GitHub workspace")
    return result


def shard_spec(plan, shard_id):
    matches = [s for s in plan["shards"] if s["id"] == shard_id]
    require(len(matches) == 1, "Unexpected shard identifier")
    return matches[0]


def check_command(command, argv, cwd, timeout):
    require(command["command"] == [str(x) for x in argv], "Recorded command arguments changed")
    require(command["cwd"] == str(cwd), "Recorded command working directory changed")
    require(type(command["timeout_seconds"]) is int and 1 <= command["timeout_seconds"] <= timeout, "Recorded command timeout changed")


def raw_commands(root, *, allow_cache_retry=False):
    commands = read_json(file_at(root, "commands.json"))
    labels = [c["label"] for c in commands]
    require(len(labels) == len(set(labels)), "Duplicate command label")
    streams = []
    for c in commands:
        successful = c["exit_code"] == 0 and not c.get("timed_out") and not c.get("launch_error")
        optional_cache_failure = allow_cache_retry and c["label"] == "mathlib-cache" and "mathlib-cache-retry" in labels
        require(successful or optional_cache_failure, "Failed command in successful proof/environment")
        pair = []
        for key in ("stdout", "stderr"):
            stream = file_at(root, c[key]["path"])
            require_binding(stream, c[key])
            pair.append(stream.read_bytes())
        streams.append(pair)
    return commands, streams, {label: i for i, label in enumerate(labels)}


def copy_file(source, root, relative):
    dest = Path(root).joinpath(*safe_path(relative).parts)
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dest)
    return dest


def validate_object_inventory(root, entries):
    names = [entry["module"] for entry in entries]
    require(len(names) == len(set(names)), "Duplicate object manifest entry")
    for name in names:
        module_name(name, exported=True)
    expected_paths = ["manifest.json"] + ["objects/" + module_path(n) for n in names]
    require(all_files(root) == sorted(expected_paths), "Extra, missing or reserved object in artifact")
    for entry in entries:
        require_binding(file_at(root, "objects/" + module_path(entry["module"])), entry)


def merge_object_binding(canonical, name, expected, path):
    module_name(name, exported=True)
    if name in canonical:
        require(bound(expected) == canonical[name][0], "Shared dependency object mismatch: " + name)
    else:
        canonical[name] = (bound(expected), path)

def module_name(name, *, exported=False):
    require(type(name) is str and NAME.fullmatch(name), "Invalid module name")
    if exported:
        borrowed, _ = borrowed_dependencies({"dependency_profile":"compact14_1a4f_054d3f13"})
        allowed = ORIGINAL | {x["module"] for x in borrowed}
        require(name not in RESERVED and (name in allowed or name.startswith("E128Session46fb.")),
                "Object is outside the fixed or owned namespaces")
    return name


def validate_plan(plan):
    require((plan.get("schema_version"),plan.get("kind")) == (1,"E128_D2_FULL_SHARDS"), "Wrong full-d2 plan")
    require(plan.get("scope") == "full_d2_core" and plan.get("seed_path") == SEED and
            plan.get("domain_binding") == DOMAIN_BINDING, "Exact empty-seed full D2 scope required")
    require(plan.get("whole_domain_binding") is True and plan.get("full_D2_donor_proved") is False and
            plan.get("registered_stock_verdict") is None, "Frozen full D2 scope cannot carry a completed proof or stock verdict")
    require((plan.get("leaf_count"),plan.get("branch_count"),plan.get("group_count")) == (LEAVES,LEAVES-1,GROUPS),
            "Exact full-d2 coverage differs")
    for key in ("source_commit","source_tree","source_base_commit"):
        require(re.fullmatch(r"[a-f0-9]{40}",plan.get(key,"")), "Immutable source commit/tree required")
    require(plan["pins"] == binding(HARNESS/"pins.json") and
            plan["original_inputs"] == binding(HARNESS/"originals.json") and
            plan["compact14_inputs"] == binding(HARNESS/"compact14.json"), "Reviewed dependency pins changed")
    for entry in plan["harness_files"]:
        require(entry["path"] == PREFIX + "/harness/" + Path(entry["path"]).name, "Harness binding path differs")
        require_binding(HARNESS/Path(entry["path"]).name,entry)
    require({Path(x["path"]).name for x in plan["harness_files"]} == set(HARNESS_FILES), "Incomplete base harness binding")
    for entry in plan["adapter_files"]:
        require(entry["path"] == CONTROL + "/" + Path(entry["path"]).name and entry["path"].endswith(".py"),
                "Adapter binding scope differs")
        require_binding(HERE/Path(entry["path"]).name,entry)
    require({Path(x["path"]).name for x in plan["adapter_files"]} == {p.name for p in HERE.glob("*.py")},
            "Incomplete adapter binding")
    source = plan["source_materialization"]
    for key,name in (("request","request.json"),("commit_payload","commit-payload.txt")):
        entry = source[key]
        require(entry["path"] == CONTROL + "/source/" + name, "Materialization control path differs")
        require_binding(HERE/"source"/name,entry)
    require(source["materializer"]["path"] == CONTROL + "/materialize.py", "Materializer path differs")
    require_binding(HERE/"materialize.py",source["materializer"])
    sr = read_json(HERE/"source/request.json")
    require((sr["derived_commit"],sr["derived_tree"],sr["base_commit"]) ==
            (plan["source_commit"],plan["source_tree"],plan["source_base_commit"]), "Source transport identity differs")
    require(sr["scope"] == "full_d2_core" and sr["seed_path"] == SEED, "Source transport scope differs")
    borrowed,_ = borrowed_dependencies({"dependency_profile":"compact14_1a4f_054d3f13"})
    common = [m["module"] for m in originals()+borrowed] + COMMON_OWN
    require(plan["common_modules"] == common and len(common)==14, "Common source closure differs")
    require(plan["common_theorems"] == COMMON_THEOREMS, "Common named theorem coverage differs")
    shards = plan["shards"]
    require([s["id"] for s in shards] == [f"s{i:02d}" for i in range(SHARDS)], "Expected24 fixed shards")
    all_ids = []
    for shard in shards:
        ids = shard["leaf_ids"]
        require(type(ids) is list and 1 <= len(ids) <= 80 and
                all(type(i) is int and 0 <= i < LEAVES for i in ids) and ids == sorted(set(ids)),
                "Shard leaf IDs invalid")
        require(shard["exports"] == common + [LEAF_MODULES[i] for i in ids], "Shard export coverage differs")
        require(shard["request"]["path"] == CONTROL + "/requests/" + shard["id"] + ".json", "Request scope differs")
        all_ids += ids
    require(sorted(all_ids) == list(range(LEAVES)), "Missing/duplicate full-d2 leaf assignment")
    require(plan["assembly"]["imported_modules"] == sorted(common+LEAF_MODULES), "Import union differs")
    require(plan["assembly"]["new_modules"] == NEW_MODULES, "Semantic assembly module order differs")
    require(plan["assembly"]["request"]["path"] == CONTROL + "/requests/assembly.json", "Final request scope differs")
    require(plan["workflow_path"] == WORKFLOW, "Workflow identity differs")
    require(plan["plan_path"] == CONTROL + "/plans/full-d2.json", "Plan path differs")
    return plan


def validate_request(plan,spec,request,*,assembly=False):
    validate_support_request(request)
    require(request["source_commit"] == plan["source_commit"] and request["source_tree"] == plan["source_tree"],
            "Request source differs from plan")
    require(request["spec"]["mode"] == ("full_d2_endpoint" if assembly else "support_lemma") and request.get("registered_stock_verdict") is None,
            "Left6 support-only request required")
    require(request["pins"] == plan["pins"] and request["original_inputs"] == plan["original_inputs"] and
            request["compact14_inputs"] == plan["compact14_inputs"], "Request/runtime closure differs")
    names = [m["module"] for m in request["modules"]]
    expected = plan["common_modules"]+LEAF_MODULES+NEW_MODULES if assembly else spec["exports"]
    require(names == expected, "Full ordered request closure differs")
    require(request["spec_path"] == CONTROL + "/specs/" + ("assembly" if assembly else spec["id"]) + ".json",
            "Committed spec path differs")
    require(request["spec"]["contract_path"] == CONTROL + "/contracts/" +
            ("assembly" if assembly else spec["id"]) + ".lean", "Literal guard path differs")
    targets = request["theorems"]
    required = set(plan["common_theorems"])
    if assembly:
        required |= {f"E128Session46fb.D2FullGroup{i//32:04d}.node{i:05d}" for i in range(LEAVES-1)}
        required.update({"E128Session46fb.D2FullRoot.core", "E128Session46fb.TwoRows.literalCoreRows",
                         "E128Session46fb.TwoRows.literalCoreRow_of_sparse",
                         "E128Session46fb.D2FullResult.donor", "E128Session46fb.D2FullResult.rows"})
        require(request["spec"].get("donor_theorem") == "E128Session46fb.D2FullResult.donor" and
                request["spec"].get("transfer_theorem") == "E128Session46fb.D2FullResult.rows" and
                request["spec"].get("transfer_selector", "explicit_rows") == "explicit_rows",
                "Original full D2 donor/row endpoints differ")
        contract_names = FINAL_CONTRACT_NAMES
    else:
        required |= {LEAF_MODULES[i]+"."+suffix for i in spec["leaf_ids"] for suffix in LEAF_SUFFIXES}
        contract_names = [f"E128Expected46fb.full_d2_cell{i:04d}_type" for i in spec["leaf_ids"]]
    require(set(targets) == required and len(targets)==len(required), "Named theorem coverage differs")
    require(request["contract"]["theorems"] == contract_names, "Independent literal contract coverage differs")
    require(request["compile_timeout_seconds"] <= 1800 and request["kernel_timeout_seconds"] <= 1800 and
            request["total_timeout_seconds"] <= 14400, "Bounded strict timeouts required")
    return names


def runtime_identity(runtime):
    pins = read_json(HARNESS/"pins.json")
    require(runtime.get("status")=="prepared" and runtime["pins"]==binding(HARNESS/"pins.json"), "Exact prepared runtime required")
    require(runtime["package_revisions"]==pins["packages"] and
            runtime["authenticated_release"] == {"verified_by_bootstrap":True,"archive_sha256":pins["lean_release_sha256"]},
            "Authenticated release/package closure differs")
    require(pins["compiler_commit"] in runtime["compiler_version"] and "4.33.1" in runtime["compiler_version"],
            "Compiler identity differs")
    return {k:runtime[k] for k in ("pins","package_revisions","compiler_version","binaries",
                                  "mathlib_root_object","formal_manifest","authenticated_release")}


def runtime_snapshot_labels(label,pins):
    result = [label+"-formal-head",label+"-formal-clean"]
    for name in pins["packages"]:
        result += [label+"-"+name+"-head",label+"-"+name+"-clean"]
    return result


def authenticate_proof(evidence,plan,spec,identity,*,objects_root=None,assembly=False):
    evidence=Path(evidence)
    request_path=file_at(evidence,"request.json")
    require_binding(request_path,spec["request"])
    request=read_json(request_path)
    names=validate_request(plan,spec,request,assembly=assembly)
    runtime_path=file_at(evidence,"runtime.json")
    runtime=read_json(runtime_path); runtime_key=runtime_identity(runtime)
    verdict=read_json(file_at(evidence,"verdict.json"))
    require(verdict.get("status")=="passed" and verdict["request"]==binding(request_path) and
            verdict["runtime"]==binding(runtime_path), "Unsuccessful or mismatched proof verdict")
    require(verdict["source_commit"]==plan["source_commit"] and verdict["source_tree"]==plan["source_tree"],
            "Proof source identity differs")
    require(verdict["github_run"]==identity["run_id"] and verdict["github_run_attempt"]==identity["run_attempt"] and
            verdict["github_sha"]==identity["control_commit"] and verdict["harness_commit"]==identity["control_commit"],
            "Proof is from another run, attempt or control commit")
    require(verdict["mode"]==("full_d2_endpoint" if assembly else "support_lemma") and verdict.get("registered_stock_verdict") is None and
            verdict.get("full_Erdos128_proved") is False and verdict.get("exact_d2_endpoint") is assembly,
            "Proof verdict scope differs from its exact requested endpoint")
    require(verdict["pins"]==plan["pins"] and verdict["original_inputs"]==plan["original_inputs"] and
            verdict["compact14_inputs"]==plan["compact14_inputs"], "Proof dependency binding differs")
    for name in ("pins.json","originals.json","compact14.json"):
        require_binding(file_at(evidence,name),binding(HARNESS/name))
    commands,streams,labels=raw_commands(evidence)
    workspace=Path(identity["workspace"]); build=workspace/("e128-full-d2-final-proof/objects" if assembly else "e128-full-d2-shard-proof/objects"); repo=workspace/"control"
    formal=Path(runtime["formal_directory"]); compiler=runtime["compiler"]; checker=runtime["checker"]; lake=runtime["lake"]
    pins=read_json(HARNESS/"pins.json")
    def check(label,argv,cwd,timeout=60,output=None):
        require(label in labels,"Missing raw command: "+label)
        i=labels[label]; check_command(commands[i],argv,cwd,timeout)
        if output is not None:
            require(streams[i][0].decode().strip()==output,"Raw command output differs: "+label)
        return i
    p=check("genuine-lake-path",[lake,"env","printenv","LEAN_PATH"],formal,120)
    actual_path=os.pathsep.join([str(formal)]+[str((formal/x).resolve()) for x in streams[p][0].decode().strip().split(os.pathsep) if x])
    require(actual_path==runtime["vars"]["LEAN_PATH"],"Genuine Lake path differs")
    check("compiler-version",[compiler,"--version"],build,output=runtime["compiler_version"])
    check("source-commit",["git","rev-parse",plan["source_commit"]+"^{commit}"],repo,output=plan["source_commit"])
    check("source-tree",["git","rev-parse",plan["source_commit"]+"^{tree}"],repo,output=plan["source_tree"])
    check("harness-commit",["git","rev-parse","HEAD"],repo,output=identity["control_commit"])
    snapshot_expected={"formal_commit":pins["formal_commit"],"packages":pins["packages"],
                       "manifest":runtime["formal_manifest"],"binaries":runtime["binaries"]}
    for phase in ("before","after"):
        require(read_json(file_at(evidence,"runtime-"+phase+".json"))==snapshot_expected,"Runtime snapshot differs")
        check(phase+"-formal-head",["git","rev-parse","HEAD"],formal,output=pins["formal_commit"])
        for name,directory in [("formal",formal)]+[(n,formal/".lake/packages"/n) for n in pins["packages"]]:
            if name!="formal":
                check(phase+"-"+name+"-head",["git","rev-parse","HEAD"],directory,output=pins["packages"][name])
            check(phase+"-"+name+"-clean",["git","status","--porcelain","--untracked-files=no"],directory,output="")
    expected_sources=request["modules"]+request["data"]
    require(len(verdict["sources"])==len(expected_sources),"Source coverage differs")
    available=set()
    for i,(entry,stored) in enumerate(zip(expected_sources,verdict["sources"])):
        require(stored["path"]==entry["path"] and bound(stored)==bound(entry),"Stored source differs")
        path=file_at(evidence,stored["snapshot"]); require_binding(path,entry)
        pos=check(f"source-{i:04d}",["git","show",plan["source_commit"]+":"+entry["path"]],repo,120)
        require(byte_binding(streams[pos][0])==bound(entry),"Immutable source stdout differs")
        if "module" in entry:
            require(stored["snapshot"]=="objects/"+module_path(entry["module"],".lean"),"Module snapshot path differs")
            if i>=4: source_gate(path.read_bytes(),available,entry["path"])
            available.add(entry["module"])
    contract=request["contract"]; guard=contract["module"]; all_modules=names+[guard]
    require_binding(file_at(evidence,"objects/"+module_path(guard,".lean")),contract)
    compiled_modules=(plan["assembly"]["new_modules"]+[guard]) if assembly else all_modules
    stages=[(k,n) for n in compiled_modules for k in ("strict_compile","fresh_kernel")]
    require([(s["kind"],s["module"]) for s in verdict["stages"]]==stages,"Strict/kernel coverage differs")
    expected_labels=["genuine-lake-path","compiler-version","source-commit","source-tree","harness-commit"]
    if assembly:
        expected_labels += ["activation-plan","activation-request"]
        require(verdict.get("original_d2_donor_verified") is True and verdict.get("full_D2_donor_proved") is True and
                verdict.get("two_original_rows") is True and verdict.get("retained_seed_path")==[],
                "Final acceptance lacks exact original D2/rows or has a retained seed")
        for role,rel in (("plan",plan["plan_path"]),("request",plan["assembly"]["request"]["path"])):
            pos=check("activation-"+role,["git","show",identity["control_commit"]+":"+rel],repo,120)
            require(streams[pos][0]==file_at(evidence,role+".json").read_bytes(),"Activation control bytes differ")
        require(read_json(file_at(evidence,"plan.json"))==plan,"Final plan differs")
        imported=verdict["imports"]
        require([x["module"] for x in imported["objects"]]==plan["assembly"]["imported_modules"] and
                imported["runtime_identity"]==runtime_key and imported["identity"]==identity,
                "Final imported object identity differs")
    expected_labels+=runtime_snapshot_labels("before",pins)
    expected_labels += [f"source-{i:04d}" for i in range(len(expected_sources))]
    expected_labels += [p+n for n in compiled_modules for p in ("compile-","kernel-")]
    expected_labels += ["named-axioms"]+runtime_snapshot_labels("after",pins)
    require([c["label"] for c in commands]==expected_labels,"Original runner command sequence differs")
    used=[]
    for stage in verdict["stages"]:
        n=stage["module"]; pos=stage["command_index"]
        require(type(pos) is int and 0<=pos<len(commands) and stage["exit"]==0,"Invalid stage reference")
        used.append(pos)
        if stage["kind"]=="strict_compile":
            argv=[compiler,"-j1","-DElab.async=false","-DwarningAsError=true","-o",module_path(n),module_path(n,".lean")]
            label="compile-"+n; timeout=request["compile_timeout_seconds"]
            require(not DIAGNOSTIC.search(b"".join(streams[pos])),"Forbidden compiler diagnostic")
        else:
            argv=[checker,"--verbose",n]; label="kernel-"+n; timeout=request["kernel_timeout_seconds"]
        require(labels[label]==pos,"Stage does not reference its original command")
        check(label,argv,build,timeout)
    require(used==sorted(set(used)),"Reused or reordered stage command")
    require([x["module"] for x in verdict["objects"]]==all_modules,"Object coverage differs")
    objects={x["module"]:bound(x) for x in verdict["objects"]}
    if assembly:
        require(all(objects[x["module"]]==bound(x) for x in verdict["imports"]["objects"]),
                "Imported object bytes changed during assembly")
    if objects_root is not None:
        require(sorted(p for p in all_files(objects_root) if p.endswith(".olean"))==
                sorted(module_path(n) for n in all_modules),"Unexpected compiled object")
        for n in all_modules: require_binding(file_at(objects_root,module_path(n)),objects[n])
    targets=request["borrowed_theorems"]+request["theorems"]+contract["theorems"]
    lines=["import "+n for n in all_modules]+[""]; expected_lines={}
    for target in targets:
        lines.append("#print axioms _root_."+target); expected_lines[target]=len(lines)
    audit_raw=("\n".join(lines)+"\n").encode()
    require(byte_binding(audit_raw)==verdict["audit_source"],"Named-audit source binding differs")
    require(file_at(evidence,"objects/E128AxiomAudit46fb.lean").read_bytes()==audit_raw,"Named-audit actual source differs")
    pos=check("named-axioms",[compiler,"--json","-j1","-DElab.async=false","-DwarningAsError=true","E128AxiomAudit46fb.lean"],
              build,request["compile_timeout_seconds"])
    require(streams[pos][1]==b"","Unexpected named-audit stderr")
    reports=axiom_reports(streams[pos][0],"E128AxiomAudit46fb.lean",expected_lines,pins["allowed_axioms"])
    require(reports==verdict["named_axioms"],"Named-audit raw JSON differs from verdict")
    controlled=read_json(file_at(evidence,"controlled-environment.json"))
    require(controlled["LEAN_PATH"]==str(build)+os.pathsep+actual_path and controlled["LEAN_NUM_THREADS"]=="1",
            "Controlled import path or synchronous runtime differs")
    return {"runtime_identity":runtime_key,"objects":{n:objects[n] for n in names},
            "verdict":binding(evidence/"verdict.json"),"commands":binding(evidence/"commands.json"),
            "source_commit":request["source_commit"],"source_tree":request["source_tree"],"request":binding(request_path),
            "named_axiom_targets":len(targets),"strict_compile_kernel_pairs":len(compiled_modules)}


def authenticate_materialization(root,plan,identity):
    root=Path(root)
    require(read_json(file_at(root,"plan.json"))==plan,"Source materialization plan differs")
    controls=plan["source_materialization"]
    for key,name in (("request","request.json"),("commit_payload","commit-payload.txt"),("materializer","materialize.py")):
        require_binding(file_at(root,"control/"+name),controls[key])
    request=read_json(file_at(root,"control/request.json"))
    report=read_json(file_at(root,"materialization.json"))
    require(report["status"]=="VERIFIED_GIT_OBJECTS_MATERIALIZED" and
            report["wrote_only_content_addressed_git_objects"] is True and
            report["remote_ref_or_commit_created"] is False and report["lean_compilation_performed"] is False and
            report["mathematical_or_stock_acceptance"] is False,"Invalid source materialization result")
    require(report["control_commit"]==identity["control_commit"] and report["scope"]=="full_d2_core" and
            report["seed_path"]==SEED,"Materialization identity or premise differs")
    for key in ("base_commit","base_tree","derived_commit","derived_tree","total_source_bytes"):
        require(report[key]==request[key],"Materialization request/report differs")
    require(report["derived_commit"]==plan["source_commit"] and report["derived_tree"]==plan["source_tree"] and
            report["base_commit"]==plan["source_base_commit"],"Materialized source differs from plan")
    for key in ("request","commit_payload","materializer"):
        require(report[key]==bound(controls[key]),"Materialization control bytes differ")
    require(report["archive"]==bound(request["archive"]) and
            report["compressed_manifest"]==bound(request["manifest"]) and
            report["decoded_manifest"]==request["decoded_manifest"],"Archive/manifest binding differs")
    require(report["verified_source_members"]==request["generated_sources"] and
            report["existing_sources_preserved"]==request["existing_sources_preserved"],"Materialized coverage differs")
    require(report["repository_state_before"]==report["repository_state_after"] and
            report["repository_state_before"]["head"]==identity["control_commit"],"Source transport changed Git state")
    commands,streams,labels=raw_commands(root)
    require([x["label"] for x in commands]==["materialize-exact-source"],"Materialization command coverage differs")
    workspace=Path(identity["workspace"]); repo=workspace/"control"
    check_command(commands[0],["python3","-I",str(repo/controls["materializer"]["path"]),"materialize",
        "--repository",str(repo),"--request",str(repo/controls["request"]["path"]),
        "--output",str(workspace/"e128-full-d2-source/materialization.json"),"--write"],workspace,600)
    require(streams[0][1]==b"","Unexpected source materialization stderr")
    summary={k:report[k] for k in ("status","derived_tree","derived_commit","verified_source_members","lean_compilation_performed")}
    require(json.loads(streams[0][0])==summary,"Materializer stdout differs")
    return {"report":binding(root/"materialization.json"),"commands":binding(root/"commands.json"),
            "derived_commit":report["derived_commit"],"derived_tree":report["derived_tree"],
            "verified_source_members":report["verified_source_members"]}


def authenticate_environment(environment, runtime):
    environment = Path(environment)
    require_binding(file_at(environment, "runtime.json"), byte_binding((json.dumps(runtime, indent=2, sort_keys=True) + "\n").encode()))
    pins = read_json(HARNESS / "pins.json")
    runtime_key = runtime_identity(runtime)
    result = read_json(file_at(environment, "result.json"))
    require(result["status"] == "prepared" and result["pins"] == runtime["pins"] and result["runtime"] == "runtime.json",
            "Environment result was not prepared at the exact pins")
    require(result["lean_release_archive"]["sha256"] == pins["lean_release_sha256"] and
            result["lean_release_archive"]["bytes"] > 0, "Lean release archive binding mismatch")
    manifest_path = file_at(environment, "lake-manifest.json")
    require_binding(manifest_path, result["formal_manifest"])
    manifest = read_json(manifest_path)
    require(len(manifest["packages"]) == len(pins["packages"]), "Package manifest has duplicate/extra entries")
    require({p["name"]: p["rev"] for p in manifest["packages"]} == pins["packages"], "Formal package manifest revision mismatch")
    commands, streams, labels = raw_commands(environment, allow_cache_retry=True)
    formal = Path(runtime["formal_directory"])
    require(formal.is_absolute(), "Formal directory is not absolute")
    compiler, lake = runtime["compiler"], runtime["lake"]
    required = {"download-lean", "extract-lean", "formal-init", "formal-remote", "formal-fetch",
                "formal-checkout", "compiler-version", "formal-commit", "formal-clean", "mathlib-cache", "lake-path"}
    required |= {"package-" + name for name in pins["packages"]}
    required |= {"package-clean-" + name for name in pins["packages"]}
    require(set(labels) == required or set(labels) == required | {"mathlib-cache-retry"}, "Environment command coverage differs")
    def check(label, argv, cwd, timeout=1800, output=None):
        i = labels[label]
        check_command(commands[i], argv, cwd, timeout)
        if output is not None:
            require(streams[i][0].decode().strip() == output, "Pinned environment command output mismatch: " + label)
    check("formal-init", ["git", "init"], formal)
    check("formal-remote", ["git", "remote", "add", "origin", pins["formal_repository"]], formal)
    check("formal-fetch", ["git", "fetch", "--depth=1", "--no-tags", "origin", pins["formal_commit"]], formal, 600)
    check("formal-checkout", ["git", "checkout", "--detach", pins["formal_commit"]], formal)
    check("compiler-version", [compiler, "--version"], formal, output=runtime["compiler_version"])
    check("formal-commit", ["git", "rev-parse", "HEAD"], formal, output=pins["formal_commit"])
    check("formal-clean", ["git", "status", "--porcelain", "--untracked-files=no"], formal, output="")
    check("mathlib-cache", [lake, "exe", "cache", "get"], formal)
    if "mathlib-cache-retry" in labels:
        check("mathlib-cache-retry", [lake, "exe", "cache", "get"], formal)
        retry = commands[labels["mathlib-cache-retry"]]
        require(retry["exit_code"] == 0 and not retry.get("timed_out") and not retry.get("launch_error"), "Cache retry failed")
    for name, revision in pins["packages"].items():
        check("package-" + name, ["git", "rev-parse", "HEAD"], formal / ".lake/packages" / name, output=revision)
        check("package-clean-" + name, ["git", "status", "--porcelain", "--untracked-files=no"], formal / ".lake/packages" / name, output="")
    check("lake-path", [lake, "env", "printenv", "LEAN_PATH"], formal)
    original_path = streams[labels["lake-path"]][0].decode().strip()
    expected_path = os.pathsep.join([str(formal)] + [str((formal / x).resolve()) for x in original_path.split(os.pathsep) if x])
    require(runtime["vars"]["LEAN_PATH"] == expected_path, "Runtime search path differs from the genuine Lake output")
    download = commands[labels["download-lean"]]
    archive = download["command"][6]
    temp = str(Path(archive).parent)
    check("download-lean", ["curl", "--fail", "--location", "--retry", "3", "--output", archive, pins["lean_release_url"]], temp, 1200)
    toolchain = str(Path(compiler).parent.parent)
    check("extract-lean", ["tar", "--zstd", "-xf", archive, "--strip-components=1", "-C", toolchain], temp, 1200)
    require(runtime["mathlib_root_object"]["bytes"] > 0, "Missing genuine Mathlib root object binding")
    return {"runtime_identity": runtime_key, "result": binding(environment / "result.json"),
            "formal_manifest": binding(manifest_path), "commands": binding(environment / "commands.json"),
            "initial_cache_attempt_exit": commands[labels["mathlib-cache"]]["exit_code"]}


def package(plan_path,shard_id,proof,environment,materialization,receipt,objects):
    plan=validate_plan(read_json(plan_path)); spec=shard_spec(plan,shard_id); identity=github_identity()
    proof=Path(proof).resolve()
    checked=authenticate_proof(proof,plan,spec,identity,objects_root=proof/"objects")
    require_binding(file_at(environment,"runtime.json"),binding(proof/"runtime.json"))
    env_auth=authenticate_environment(environment,read_json(proof/"runtime.json"))
    source_auth=authenticate_materialization(materialization,plan,identity)
    receipt,objects=empty_directory(receipt),empty_directory(objects)
    for p in all_files(proof):
        if p.startswith("objects/") and not p.endswith(".lean"): continue
        name="original-produced-SHA256SUMS" if p=="SHA256SUMS" else p
        copy_file(file_at(proof,p),receipt,"evidence/"+name)
    for source,prefix in ((environment,"environment/"),(materialization,"source-materialization/")):
        for p in all_files(source): copy_file(file_at(source,p),receipt,prefix+p)
    copy_file(plan_path,receipt,"plan.json")
    for entry in plan["harness_files"]+plan["adapter_files"]:
        src=HARNESS/Path(entry["path"]).name if "/harness/" in entry["path"] else HERE/Path(entry["path"]).name
        copy_file(src,receipt,"control/"+entry["path"])
    exported=[]
    for name in spec["exports"]:
        copy_file(file_at(proof/"objects",module_path(name)),objects,"objects/"+module_path(name))
        exported.append({"module":name,**checked["objects"][name]})
    files=[{"path":p,**binding(file_at(receipt,p))} for p in all_files(receipt)]
    bundle={"schema_version":1,"kind":"E128_D2_FULL_CHECKED_OBJECT_BUNDLE","shard_id":shard_id,
        "leaf_ids":spec["leaf_ids"],"identity":identity,"plan":binding(plan_path),"authentication":checked,
        "environment_authentication":env_auth,"source_materialization":source_auth,"objects":exported,
        "receipt_files":files,"reserved_guard_audit_objects_exported":False,"whole_domain_binding":False,
        "full_D2_donor_proved":False,"registered_stock_verdict":None}
    write_json(receipt/"bundle.json",bundle)
    write_json(objects/"manifest.json",{"schema_version":1,"shard_id":shard_id,"identity":identity,
        "bundle":binding(receipt/"bundle.json"),"objects":exported})
    index="".join(binding(file_at(receipt,p))["sha256"]+"  "+p+"\n" for p in all_files(receipt))
    (receipt/"receipt-SHA256SUMS").write_bytes(index.encode())
    return bundle


def validate_bundle(plan_path,shard_id,receipt,objects,identity):
    plan=validate_plan(read_json(plan_path)); spec=shard_spec(plan,shard_id)
    receipt,objects=Path(receipt),Path(objects); bundle_path=file_at(receipt,"bundle.json"); bundle=read_json(bundle_path)
    require(bundle.get("kind")=="E128_D2_FULL_CHECKED_OBJECT_BUNDLE" and bundle["identity"]==identity and
            bundle["shard_id"]==shard_id,"Wrong artifact kind/run/control/shard")
    require(bundle["plan"]==binding(plan_path) and bundle["leaf_ids"]==spec["leaf_ids"],"Bundle plan/coverage differs")
    require(bundle["reserved_guard_audit_objects_exported"] is False and bundle["whole_domain_binding"] is False and
            bundle["full_D2_donor_proved"] is False and bundle["registered_stock_verdict"] is None,"Bundle scope differs")
    entries=bundle["receipt_files"]; paths=[x["path"] for x in entries]
    require(len(paths)==len(set(paths)) and all_files(receipt)==sorted(paths+["bundle.json","receipt-SHA256SUMS"]),
            "Extra/missing/duplicate receipt file")
    for entry in entries: require_binding(file_at(receipt,entry["path"]),entry)
    index="".join(binding(file_at(receipt,p))["sha256"]+"  "+p+"\n"
                  for p in all_files(receipt) if p!="receipt-SHA256SUMS")
    require(file_at(receipt,"receipt-SHA256SUMS").read_bytes()==index.encode(),"Receipt index differs")
    require_binding(file_at(receipt,"plan.json"),binding(plan_path))
    for entry in plan["harness_files"]+plan["adapter_files"]:
        require_binding(file_at(receipt,"control/"+entry["path"]),entry)
    checked=authenticate_proof(receipt/"evidence",plan,spec,identity)
    require(checked==bundle["authentication"],"Raw proof authentication differs")
    env_auth=authenticate_environment(receipt/"environment",read_json(receipt/"evidence/runtime.json"))
    require(env_auth==bundle["environment_authentication"],"Environment authentication differs")
    source_auth=authenticate_materialization(receipt/"source-materialization",plan,identity)
    require(source_auth==bundle["source_materialization"],"Source transport authentication differs")
    require([x["module"] for x in bundle["objects"]]==spec["exports"],"Exported object list differs")
    require(read_json(file_at(objects,"manifest.json"))=={"schema_version":1,"shard_id":shard_id,"identity":identity,
        "bundle":binding(bundle_path),"objects":bundle["objects"]},"Receipt/object manifest differs")
    validate_object_inventory(objects,bundle["objects"])
    for entry in bundle["objects"]:
        require(bound(entry)==checked["objects"][entry["module"]],"Exported object lacks matching strict/kernel receipt")
    return bundle


def import_bundles(plan_path,inputs,build,identity):
    plan=validate_plan(read_json(plan_path))
    require(sorted(inputs)==[s["id"] for s in plan["shards"]],"Missing/unexpected shard bundle")
    build=Path(build); require(build.is_dir() and not any(build.iterdir()),"Import destination must be fresh")
    canonical,runtime,receipts={},None,[]
    for spec in plan["shards"]:
        receipt,objects=inputs[spec["id"]]
        bundle=validate_bundle(plan_path,spec["id"],receipt,objects,identity)
        key=bundle["authentication"]["runtime_identity"]
        require(runtime is None or runtime==key,"Shard runtime closures differ"); runtime=key
        receipts.append({"shard_id":spec["id"],"bundle":binding(Path(receipt)/"bundle.json"),"leaf_ids":spec["leaf_ids"]})
        for entry in bundle["objects"]:
            merge_object_binding(canonical,entry["module"],entry,file_at(objects,"objects/"+module_path(entry["module"])))
    require(sorted(canonical)==plan["assembly"]["imported_modules"],"Final import coverage differs")
    for name,(expected,path) in canonical.items():
        require_binding(copy_file(path,build,module_path(name)),expected)
    return {"identity":identity,"plan":binding(plan_path),"shards":receipts,"runtime_identity":runtime,
        "objects":[{"module":n,**canonical[n][0]} for n in sorted(canonical)],
        "leaf_ids":list(range(LEAVES)),"whole_domain_binding":False,"full_D2_donor_proved":False,
        "serialized_imported_object_bytes":sum(v[0]["bytes"] for v in canonical.values()),
        "serialized_common_object_bytes":sum(canonical[n][0]["bytes"] for n in plan["common_modules"]),
        "serialized_leaf_object_bytes":sum(canonical[n][0]["bytes"] for n in LEAF_MODULES),
        "serialized_object_bytes_are_not_peak_memory_measurements":True}




def authenticate_download(index_path, report_path, bundle_root, plan, identity):
    index,report=read_json(index_path),read_json(report_path)
    require(index["identity"]==identity and report["identity"]==identity and
            index["repository"]=="tharunekam/math-work","Download run identity differs")
    run=index["run"]
    require(str(run["id"])==identity["run_id"] and str(run["run_attempt"])==identity["run_attempt"] and
            run["head_sha"]==identity["control_commit"] and run["path"].split("@")[0]==WORKFLOW,
            "Download workflow identity differs")
    expected={part+"-"+s["id"] for s in plan["shards"] for part in ("receipt","objects")}
    require(set(index["artifacts"])==expected and report["original_zip_digests_matched"] is True,
            "Download artifact coverage differs")
    root=Path(bundle_root)
    require({p.name for p in root.iterdir()}==expected,"Unexpected extracted artifact directory")
    by_name={x["artifact_name"]:x for x in report["artifacts"]}
    require(len(by_name)==len(report["artifacts"])==len(expected),"Duplicate or missing downloaded artifact")
    for key,item in index["artifacts"].items():
        name="e12846fulld2-"+key+"-"+identity["run_id"]+"-"+identity["run_attempt"]
        require(item["name"]==name and name in by_name and item["expired"] is False,"Artifact name/expiry differs")
        require(str(item["workflow_run"]["id"])==identity["run_id"] and
                item["workflow_run"]["head_sha"]==identity["control_commit"],"Artifact API run identity differs")
        got=by_name[name]
        require(got["artifact_id"]==item["id"] and got["zip_bytes"]==item["size_in_bytes"] and
                "sha256:"+got["zip_sha256"]==item["digest"] and got["original_zip_digest_matched"] is True,
                "Original artifact ZIP identity differs")
        members=got["members"]; paths=[m["path"] for m in members]
        require(len(paths)==len(set(paths)) and sorted(paths)==all_files(root/key),"Extracted member inventory differs")
        for member in members:
            raw=file_at(root/key,member["path"]).read_bytes()
            require(len(raw)==member["bytes"] and hashlib.sha256(raw).hexdigest()==member["sha256"],
                    "Extracted member byte binding differs")
    return {"artifact_index":binding(index_path),"download_report":binding(report_path),
            "same_run_artifacts":len(expected),"all_extracted_files_rehashed":True}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("plan","shard","proof","environment","materialization","receipt","objects"):
        p.add_argument("--"+name,required=True)
    a=p.parse_args()
    bundle=package(a.plan,a.shard,a.proof,a.environment,a.materialization,a.receipt,a.objects)
    print(json.dumps({"status":"SOURCE_BOUND_CONDITIONAL_OBJECT_BUNDLE_PREPARED",
                      "shard":a.shard,"objects":len(bundle["objects"]),"whole_domain_binding":False}))


if __name__=="__main__":
    main()

