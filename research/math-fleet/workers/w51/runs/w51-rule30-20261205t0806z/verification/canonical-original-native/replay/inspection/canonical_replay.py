"""Reconcile a canonical W51 original against its immutable source, toolchain, and finite experiments."""
from hashlib import sha1, sha256
from io import BytesIO
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import zipfile

audit_dir=Path(__file__).resolve().parent
root=Path.cwd()
def git(*args):
    return subprocess.check_output(["git","-C",str(root),*args])
def oid(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def canonical(entry,zipped,folder):
    run=str(entry["run"])
    sha=entry["source"]
    git("fetch","--depth=1","--no-write-fetch-head","--filter=blob:none","origin",sha)
    assert git("rev-parse",sha+"^{commit}").decode().strip()==sha
    target=Path("research/math-fleet/workers/w51/runs")
    old=target/"w51-rule30-20261204t2218z"/"lean"
    new=target/"w51-rule30-20261205t0202z"/"lean"
    current=target/"w51-rule30-20261205t0806z"
    companion=current/"candidate"/"rowland"
    native_subset=entry.get("profile")=="canonical-native-companion"
    rows={}
    for line in git("ls-tree","-r",sha,old.as_posix(),new.as_posix(),current.as_posix()).decode().splitlines():
        meta,name=line.split("\t")
        p=Path(name)
        if ((p.parent in {old,new} and p.suffix in {".lean",".json"}) or
            (p.parent==current and p.suffix in {".py",".lean",".json"}) or
            (native_subset and p.parent==companion and p.suffix in {".lean",".json"}) or
            (p.parent==current/"verification" and p.suffix==".json")):
            assert meta.startswith("100644 blob ")
            rows[name]=meta.split()[2]
    with tempfile.TemporaryDirectory() as temporary:
        tmp=Path(temporary)
        mirror=tmp/"source"
        mirror.mkdir()
        # Read Git object bytes directly, including on Windows with checkout filters.
        ordered=sorted(rows.items())
        batch=subprocess.run(["git","-C",str(root),"cat-file","--batch"],
            input=b"".join(blob.encode()+b"\n" for _,blob in ordered),
            stdout=subprocess.PIPE,check=True)
        stream=BytesIO(batch.stdout)
        for name,expected in ordered:
            header=stream.readline().decode("ascii").split()
            if len(header)!=3 or header[:2]!=[expected,"blob"]:
                raise ValueError(("Git batch header",name,expected,header))
            data=stream.read(int(header[2]))
            if oid(data)!=expected or stream.read(1)!=b"\n":
                raise ValueError(("Git batch body",name,expected))
            dest=mirror/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(data)
        assert not stream.read(1), "extra Git batch bytes"
        print("CANONICAL_SOURCES",run,len(ordered),flush=True)
        with zipfile.ZipFile(zipped) as z:
            assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
            receipt=json.loads(z.read("receipt.json"))
            assert receipt["evidence_commit"]==sha and receipt["run_id"]==run and receipt["require_warning_free"]
            formal="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
            mathlib="0df444a360eaa60ab8c11dca51a86af692955474"
            assert receipt["formal_commit"]==formal and receipt["mathlib_commit"]==mathlib
            assert z.read("formal-commit.txt").decode().strip()==formal
            assert z.read("evidence-commit.txt").decode().strip()==sha
            assert z.read("lean-toolchain").strip()==b"leanprover/lean4:v4.33.1"
            assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["lean_version"]
            assert sha256(z.read("lake-manifest.json")).hexdigest()=="c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
            formal_api="https://api.github.com/repos/google-deepmind/formal-conjectures/contents/FormalConjectures/Other/Rule30.lean?ref="+formal
            import base64, urllib.request
            with urllib.request.urlopen(formal_api,timeout=90) as response:
                baseline=json.load(response)
            baseline_bytes=base64.b64decode(baseline["content"])
            assert oid(baseline_bytes)==baseline["sha"] and z.read("CanonicalRule30.lean")==baseline_bytes
            scope="changed companion modules and their complete canonical dependency closure" if native_subset else "research helper declarations"
            assert not receipt["root_proved"] and receipt["scope"]==scope
            manifest=json.loads((mirror/new/"declarations.json").read_text())
            base={
                "ForcedEastCone":("W51.ForcedEast","east_zero east_succ canonical_restart shrinking_cone first_inward_iff fastest_inward_iff"),
                "Rule30GateWindow":("W51.Rule30Gates","step_of_no_gate constant_phase_difference gate_of_two_block_discrepancy"),
                "Rule30WestInverse":("W51.WestInverse","decode_two decode_true decode_local window_test"),
                "Rule30StripBranch":("W51.Rule30Strip","cut_of_discrepancy bounded_strip_branch"),
                "Rule30FiniteDeadline":("W51.Rule30Strip","left_exterior left_edge finite_distinguishes finite_deadline"),
                "Rule30Age17":("W51.Rule30Age17","east_initial_exact forced_east_trace first_exterior_one every_filling_fails_by_seventeen sharp_filling actual_first_failure"),
                "Rule30SolidRun":("W51.SolidRun","decode_black white_by_even_depth white_by_first_exterior_even"),
                "Rule30WestSensitivity":("W51.WestInverse","decode_last_iff forced_east_one_agrees forced_window_iff"),
                "Rule30DecoderEndpoints":("W51.WestInverse","decoder_endpoint_xor"),
                "Rule30RootCriterion":("W51.RootCriterion","all_depths_iff clock_iff_samples root_iff_inverse_mismatch"),
            }
            companion_exports={}
            if native_subset:
                companion_exports=json.loads((mirror/companion/"declarations.json").read_text())
                selected=set(entry["roots"])
                assert selected and selected<=set(companion_exports)
                all_names=set(base)|set(manifest)|set(companion_exports)
                frontier=list(selected)
                while frontier:
                    name=frontier.pop()
                    parent=companion if name in companion_exports else new if name in manifest else old
                    imports={w for line in (mirror/parent/(name+".lean")).read_text(encoding="utf-8").splitlines()
                             if line.startswith("import ") for w in line.split()[1:]}
                    next_names=(imports & all_names)-selected
                    selected.update(next_names)
                    frontier.extend(sorted(next_names))
                assert set(receipt["files"])==selected, "native companion dependency closure"
            else:
                assert set(receipt["files"])==set(base)|set(manifest), "canonical module inventory"
            print("CANONICAL_BUNDLE",run,len(receipt["files"]),flush=True)
            replay_dir=tmp/"original"
            replay_dir.mkdir()
            (replay_dir/(run+".zip")).write_bytes(zipped.read_bytes())
            script=audit_dir.parent/"verification/replay_receipt.py"
            verified=json.loads(subprocess.check_output([sys.executable,script,run,replay_dir]))
            returned=json.loads((replay_dir/run/"source-git-blobs.json").read_text())
            modules={}
            errors={}
            for name,info in receipt["files"].items():
                path=(companion if name in companion_exports else new if name in manifest else old)/(name+".lean")
                raw=z.read(name+".lean")
                expected=rows[path.as_posix()]
                assert returned[name]==oid(raw)==expected and (mirror/path).read_bytes()==raw
                if info["passed"]: assert z.read(name+".stderr")==b""
                marked=[l.removeprefix("#print axioms _root_.") for l in z.read(name+".audit.lean")[len(raw)+1:].decode().splitlines()]
                expected_names=companion_exports.get(name,manifest.get(name))
                if expected_names is None:
                    namespace,names=base[name]
                    expected_names=[namespace+'.'+d for d in names.split()]
                assert marked==expected_names
                modules[name]={"matched_git_source":expected,"path":path.as_posix(),"passed":info["passed"],"declarations":len(info["axioms"]),"exit":info["exit"]}
                if not info["passed"]:
                    msgs=[json.loads(line) for line in z.read(name+".stdout").splitlines()]
                    issues=[m for m in msgs if m.get("severity") in {"warning","error"}]
                    errors[name]={"exit":info["exit"],"diagnostics":issues,"stderr":z.read(name+".stderr").decode()}
                    for m in issues: print("ORIGINAL_DIAGNOSTIC",run,name,json.dumps(m,ensure_ascii=False),flush=True)
            num=z.read("numerical.json") if "numerical.json" in z.namelist() else b""
            hosted=json.loads(num) if num.strip() else None
            expected=entry.get("expected_numerical_differences")
            if expected is None:
                fresh=json.loads(subprocess.check_output([sys.executable,mirror/current/"replay_numerical_audits.py"]))
                assert len(fresh["matched_receipts"])==16
                if hosted is not None: assert fresh==hosted
            else:
                import ast
                assert hosted is None
                runner=mirror/current/"replay_numerical_audits.py"
                spec=next(node for node in ast.walk(ast.parse(runner.read_text()))
                          if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name)
                          and node.targets[0].id=="experiments")
                experiments=ast.literal_eval(spec.value)
                assert len(experiments)==16
                matched={}
                differences={}
                for name,reference in experiments.items():
                    checked=json.loads(subprocess.check_output([sys.executable,mirror/current/("audit_"+name+".py")]))
                    raw=(mirror/current/"verification"/(reference+".json")).read_bytes()
                    original=json.loads(raw)
                    assert checked.keys()==original.keys()
                    fields={field:{"recorded":original[field],"actual":checked[field]}
                            for field in checked if checked[field]!=original[field]}
                    if fields:
                        differences[name]=fields
                    else:
                        matched[name]=sha256(raw).hexdigest()
                assert differences==expected
                fresh={"matched_receipts":matched,"historical_differences":differences,
                       "compared_experiments":len(experiments),"all_numerical_fields_matched":
                       all(set(fields) <= {"source_sha256","prerequisite_sha256","western_odd_scales_sha256","proof_source_sha256"}
                           for fields in differences.values())}
            assert verified["passed"]==receipt["passed"] and verified["modules"]==sum(v["passed"] for v in modules.values())
    out={"run":entry["run"],"job":entry["job"],"artifact":entry["artifact"],"digest":entry["digest"],"bytes":entry["bytes"],"source_commit":sha,"source_tree":git("rev-parse",sha+"^{tree}").decode().strip(),"version":receipt["lean_version"],"modules":modules,"passed":receipt["passed"],"root_proved":False,"hosted_numerical":hosted,"independent_numerical":fresh,"formal_commit":receipt["formal_commit"],"mathlib_commit":receipt["mathlib_commit"]}
    (folder/"immutable-provenance.json").write_text(json.dumps(out,indent=2)+"\n")
    (folder/"diagnostics.json").write_text(json.dumps(errors,indent=2)+"\n")
    return out
