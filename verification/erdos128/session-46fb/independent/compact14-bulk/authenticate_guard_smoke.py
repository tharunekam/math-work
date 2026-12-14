#!/usr/bin/env python3
"""Authenticate the fixed node5 full-shard guard smoke; no new proof execution."""
import argparse,hashlib,json,os,re,sys,zipfile
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,"/workspace/scratch/6742f7bf4cd6/runtime-audit-fullleft/shards/full-d2")
import bundles as B

def main():
    p=argparse.ArgumentParser();p.add_argument("--root",type=Path,required=True);a=p.parse_args()
    root=a.root.resolve();base=root/"extracted";proof=base/"e128-verification"
    archive=root/"artifact.zip"
    assert archive.stat().st_size==2336551
    assert hashlib.sha256(archive.read_bytes()).hexdigest()=="2a011e73612dafcea3a9f731b35f3badac33e10eda87814c198710a9d16b667f"
    request=B.read_json(proof/"request.json"); verdict=B.read_json(proof/"verdict.json");runtime=B.read_json(proof/"runtime.json")
    pins=B.read_json(B.HARNESS/"pins.json")
    assert B.binding(proof/"request.json")["sha256"]=="2d520ccb885db7152c9659ad34b6099fe9d58cffe7df88dddac48737857b9f93"
    B.validate_support_request(request)
    assert request["source_commit"]=="7b0fd34def33e15e9c771c7b338c47ba95d89a1a"
    assert request["source_tree"]=="8a185662c244f0ae6984105d4b3611c9c3a0806c"
    assert request["contract"]["sha256"]=="d1ee6540ea1ec70b564fdac9903e4f5dd6254e9dc580a77188999b90c2d65465"
    assert request["contract"]["theorems"]==["E128Expected46fb.full_d2_cell0000_type","E128Expected46fb.full_d2_cell0001_type"]
    assert verdict["status"]=="passed" and verdict["mode"]=="support_lemma"
    assert verdict["request"]==B.binding(proof/"request.json") and verdict["runtime"]==B.binding(proof/"runtime.json")
    assert verdict["source_commit"]==request["source_commit"] and verdict["source_tree"]==request["source_tree"]
    assert verdict["github_run"]=="49246882411" and verdict["github_run_attempt"]=="1"
    assert verdict["github_sha"]==verdict["harness_commit"]=="ab5cb5970a94ba4d19adf13d0e11bb69d92c2824"
    assert verdict["exact_d2_endpoint"] is False and verdict["two_original_rows"] is False and verdict["full_Erdos128_proved"] is False
    assert verdict["registered_stock_verdict"] is None
    for name,key in [("pins.json","pins"),("originals.json","original_inputs"),("compact14.json","compact14_inputs")]:
        assert verdict[key]==request[key]==B.binding(B.HARNESS/name)
        B.require_binding(proof/name,request[key])
    environment=B.authenticate_environment(base/"e128-environment",runtime)
    runtime_identity=B.runtime_identity(runtime)
    sums=[]
    for folder in (base/"e128-environment",proof):
        lines=(folder/"SHA256SUMS").read_text().splitlines();seen=set()
        for line in lines:
            digest,path=line.split("  ",1)
            assert re.fullmatch("[a-f0-9]{64}",digest) and path not in seen
            seen.add(path);assert B.binding(B.file_at(folder,path))["sha256"]==digest
        assert seen==set(B.all_files(folder))-{"SHA256SUMS"}
        sums.append({"path":str((folder/"SHA256SUMS").relative_to(base)),**B.binding(folder/"SHA256SUMS"),"members_checked":len(seen)})
    commands,streams,labels=B.raw_commands(proof)
    assert len(commands)==98
    build=Path("/home/runner/work/math-work/math-work/e128-verification/objects")
    repo=Path("/home/runner/work/math-work/math-work/control")
    formal=Path(runtime["formal_directory"]);compiler=runtime["compiler"];checker=runtime["checker"];lake=runtime["lake"]
    def check(label,argv,cwd,timeout=60,output=None):
        pos=labels[label];B.check_command(commands[pos],argv,cwd,timeout)
        if output is not None: assert streams[pos][0].decode().strip()==output
        return pos
    pos=check("genuine-lake-path",[lake,"env","printenv","LEAN_PATH"],formal,120)
    actual_path=os.pathsep.join([str(formal)]+[str((formal/x).resolve()) for x in streams[pos][0].decode().strip().split(os.pathsep) if x])
    assert actual_path==runtime["vars"]["LEAN_PATH"]
    check("compiler-version",[compiler,"--version"],build,output=runtime["compiler_version"])
    check("source-commit",["git","rev-parse",request["source_commit"]+"^{commit}"],repo,output=request["source_commit"])
    check("source-tree",["git","rev-parse",request["source_commit"]+"^{tree}"],repo,output=request["source_tree"])
    check("harness-commit",["git","rev-parse","HEAD"],repo,output=verdict["harness_commit"])
    snapshot={"formal_commit":pins["formal_commit"],"packages":pins["packages"],"manifest":runtime["formal_manifest"],"binaries":runtime["binaries"]}
    for phase in ("before","after"):
        assert B.read_json(proof/("runtime-"+phase+".json"))==snapshot
        check(phase+"-formal-head",["git","rev-parse","HEAD"],formal,output=pins["formal_commit"])
        for name,directory in [("formal",formal)]+[(n,formal/".lake/packages"/n) for n in pins["packages"]]:
            if name!="formal":check(phase+"-"+name+"-head",["git","rev-parse","HEAD"],directory,output=pins["packages"][name])
            check(phase+"-"+name+"-clean",["git","status","--porcelain","--untracked-files=no"],directory,output="")
    entries=request["modules"]+request["data"];assert len(entries)==len(verdict["sources"])==18
    available=set()
    for i,(entry,stored) in enumerate(zip(entries,verdict["sources"])):
        assert stored["path"]==entry["path"] and B.bound(stored)==B.bound(entry)
        path=B.file_at(proof,stored["snapshot"]);B.require_binding(path,entry)
        pos=check(f"source-{i:04d}",["git","show",request["source_commit"]+":"+entry["path"]],repo,120)
        assert B.byte_binding(streams[pos][0])==B.bound(entry)
        if "module" in entry:
            assert stored["snapshot"]=="objects/"+entry["module"].replace(".","/")+".lean"
            if i>=4:B.source_gate(path.read_bytes(),available,entry["path"])
            available.add(entry["module"])
    names=[e["module"] for e in request["modules"]]+[request["contract"]["module"]]
    assert len(names)==17 and len(set(names))==17
    B.require_binding(proof/"objects/E128Expected46fb.lean",request["contract"])
    expected_stages=[(kind,n) for n in names for kind in ("strict_compile","fresh_kernel")]
    assert [(s["kind"],s["module"]) for s in verdict["stages"]]==expected_stages
    expected_labels=["genuine-lake-path","compiler-version","source-commit","source-tree","harness-commit"]+B.runtime_snapshot_labels("before",pins)+[f"source-{i:04d}" for i in range(len(entries))]+[p+n for n in names for p in ("compile-","kernel-")]+["named-axioms"]+B.runtime_snapshot_labels("after",pins)
    assert [c["label"] for c in commands]==expected_labels
    stage_bindings=[]
    for s in verdict["stages"]:
        n=s["module"];pos=s["command_index"];assert s["exit"]==0
        if s["kind"]=="strict_compile":
            argv=[compiler,"-j1","-DElab.async=false","-DwarningAsError=true","-o",n.replace(".","/")+".olean",n.replace(".","/")+".lean"]
            label="compile-"+n;timeout=request["compile_timeout_seconds"]
            assert not B.DIAGNOSTIC.search(b"".join(streams[pos])) and streams[pos][1]==b""
            if n=="VegaDonors":
                assert len(streams[pos][0])==459 and hashlib.sha256(streams[pos][0]).hexdigest()=="4d152e37004f05e075a743eb41794500d1752941c265911f7c99dadd65ef7e57"
            else:assert streams[pos][0]==b""
        else:argv=[checker,"--verbose",n];label="kernel-"+n;timeout=request["kernel_timeout_seconds"]
        assert labels[label]==pos;check(label,argv,build,timeout)
        stage_bindings.append({"module":n,"kind":s["kind"],"command_index":pos,"stdout":commands[pos]["stdout"],"stderr":commands[pos]["stderr"]})
    assert [x["module"] for x in verdict["objects"]]==names
    for obj in verdict["objects"]:B.require_binding(proof/("objects/"+obj["module"].replace(".","/")+".olean"),obj)
    assert sorted(p for p in B.all_files(proof/"objects") if p.endswith(".olean"))==sorted(n.replace(".","/")+".olean" for n in names)
    targets=request["borrowed_theorems"]+request["theorems"]+request["contract"]["theorems"]
    assert len(targets)==len(set(targets))==47
    lines=["import "+n for n in names]+[""];expected_lines={}
    for target in targets:lines.append("#print axioms _root_."+target);expected_lines[target]=len(lines)
    raw=("\n".join(lines)+"\n").encode()
    assert B.byte_binding(raw)==verdict["audit_source"] and (proof/"objects/E128AxiomAudit46fb.lean").read_bytes()==raw
    pos=check("named-axioms",[compiler,"--json","-j1","-DElab.async=false","-DwarningAsError=true","E128AxiomAudit46fb.lean"],build,request["compile_timeout_seconds"])
    assert streams[pos][1]==b""
    reports=B.axiom_reports(streams[pos][0],"E128AxiomAudit46fb.lean",expected_lines,pins["allowed_axioms"])
    assert reports==verdict["named_axioms"]
    controlled=B.read_json(proof/"controlled-environment.json")
    assert controlled["LEAN_PATH"]==str(build)+os.pathsep+actual_path and controlled["LEAN_NUM_THREADS"]=="1"
    members=[{"path":str(p.relative_to(base)),**B.binding(p)} for p in sorted(base.rglob("*")) if p.is_file()]
    assert len(members)==383
    report={"schema_version":1,"session_id":"sess-20261214-0605-46fb","kind":"ROOT_AUTHENTICATED_NODE5_FULL_SHARD_GUARD_SMOKE","status":"PASS","github_run":"49246882411","github_run_attempt":1,"github_job":"151507012096","github_head":"ab5cb5970a94ba4d19adf13d0e11bb69d92c2824","artifact":{"id":16732317579,"name":"e128-d2-session46fb-49246882411-1","bytes":2336551,"sha256":"2a011e73612dafcea3a9f731b35f3badac33e10eda87814c198710a9d16b667f","members":383},"source_commit":request["source_commit"],"source_tree":request["source_tree"],"request":B.binding(proof/"request.json"),"contract":B.bound(request["contract"]),"verdict":B.binding(proof/"verdict.json"),"commands":B.binding(proof/"commands.json"),"raw_commands_checked":98,"strict_compile_kernel_pairs":17,"named_axiom_targets":47,"named_axioms":reports,"source_snapshots_checked":18,"object_bindings_checked":17,"runtime_identity":runtime_identity,"environment":environment,"checksums":sums,"stages":stage_bindings,"members":members,"parser_sources":[{"path":str(x),**B.binding(x)} for x in [Path(B.__file__),B.HARNESS/"common.py",B.HARNESS/"schema.py",B.HARNESS/"run.py"]],"authenticator":B.binding(Path(__file__)),"original_VegaDonors_stdout_allowed":{"bytes":459,"sha256":"4d152e37004f05e075a743eb41794500d1752941c265911f7c99dadd65ef7e57"},"scope":"Literal guard template for two already accepted conditional node5 leaves only.","full_D2_donor_proved":False,"full_Erdos128_proved":False,"registered_stock_verdict":None,"local_Lean_execution":False}
    out=root/"root-auth.json";assert not out.exists();out.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps({"status":"PASS","auth_path":str(out),"auth_binding":B.binding(out),"pairs":17,"targets":47,"commands":98,"members":383}))
if __name__=="__main__":main()
