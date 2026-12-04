"""Check the exact post-12 diagnosis, sources, observations and optional packet seal."""
import argparse
import ast
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

import yaml

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from runtime_delta import BASE, HASHES, KIND, NAMES, PACKET, SHORT, SOURCE, driver, workflow

L8_MANIFEST = "500a38b46d69eabc4aa0db252962413efe9a285d7d41004af856fca7db6372c9"
SOURCE_MANIFEST = "2b43b0c979e158f61c134d524487347bbfce770c7ae6803f95eacb270e5bb04d"
L8_RAW = "dddecee91dfdaa2a8e97f8655f7be8aeb190f5fe220df9021296332aa161a7af"
V8_RAW = "e230711061973c2e2da6a110687f53b4fb8adf89d335e0c1dbd120d1d242f6e4"


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(folder, pin=None):
    m = folder / "MANIFEST.json"
    if pin:
        assert sha(m) == pin
    records = read(m)["files"]
    names = set()
    for r in records:
        rel = Path(r["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and str(rel) not in names
        names.add(str(rel))
        f = folder / rel
        assert not f.is_symlink() and f.stat().st_size == r["bytes"] and sha(f) == r["sha256"]
    assert names | {"MANIFEST.json"} == {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()}
    return {"sha256": sha(m), "bound_files": len(records), "bound_bytes": sum(r["bytes"] for r in records)}


def verify(packet, sealed):
    baseline, source = packet.parent / BASE, packet.parent / SOURCE
    ref, review = packet / "reference", packet / "review"
    checks = {}
    for path in packet.rglob("*.py"):
        ast.parse(path.read_text())
    for path in packet.rglob("*.json"):
        read(path)
    subprocess.run(["bash", "-n", str(packet / "run_hosted.sh")], check=True, timeout=10)
    manifest(baseline, L8_MANIFEST)
    manifest(source, SOURCE_MANIFEST)
    prov = read(packet / "source-provenance.json")
    for name, r in prov["reference_files"].items():
        local = packet.parent / r["workspace_path"]
        target = ref / name
        assert target.read_bytes() == local.read_bytes() and sha(target) == r["sha256"]
        assert target.stat().st_size == r["bytes"]
    assert set(prov["reference_files"]) == {f.name for f in ref.iterdir() if f.is_file()}
    checks["syntax_frozen_source_runtime_manifests_and_reference_bytes"] = "PASS"
    prior = read(ref / "l8-helper-request.json")
    for name, rid, rh, ih, ok in [
        ("l8",47296906916,L8_RAW,"85e89f5beca290e2ab38719cbf760bb4dea4deaadb9639fa1c97b3d1a12dd327",True),
        ("v8",47299524934,V8_RAW,"0d14ef476d0c987aec589c66668e6d02450714a0ca67771c79f5ccd561c2f033",False),
    ]:
        raw, sig, recovery = (read(ref / (name+"-"+part+".json")) for part in ("receipt","integrity","recovery"))
        assert sha(ref / (name+"-receipt.json")) == rh == sig["raw_receipt_sha256"] == recovery["receipt_sha256"]
        assert sha(ref / (name+"-integrity.json")) == ih
        assert sig["run_id"] == recovery["run_id"] == rid
        assert sig["commit"] == recovery["commit"] == raw["evidence_commit"]
        assert sig["integrity_passed"] and raw["helper_check_passed"] is ok and recovery["passed"] is ok
        assert sig["hosted_helper_check_passed"] is ok
        if ok:
            assert all(recovery["gates"].values()) and len(recovery["gates"]) == 23
            assert raw["request_sha256"] == sha(ref / "l8-helper-request.json")
            expected = [n for m in prior["modules"] for n in m["declarations"]]
            assert len(expected) == 68 and set(raw["axioms"]) == set(expected)
            assert raw["compile_ledger"]["audit_theorem_names"] == expected and raw["kernel_compile_success"]
            assert all(set(a) <= {"propext","Classical.choice","Quot.sound"} for a in raw["axioms"].values())
            assert all(r["kernel_compile_success"] for r in raw["compile_ledger"]["modules"])
            assert raw["source_sha256"] == {m["name"]:m["sha256"] for m in prior["modules"]}
        else:
            assert raw["diagnostic_audit_scope"] == "successful_modules_only" and len(raw["axioms"]) == 165
            assert raw["diagnostic_failed_modules"] == ["PatternNormalization35Review"]
            row = raw["compile_ledger"]["modules"][-1]
            assert row["exit_code"] == -9 and row["stopped_for"] is None and not row["compiler_errors"]
            assert "oom_kill 0\n" in row["cgroup_memory_events_before"] and "oom_kill 1\n" in row["cgroup_memory_events_after"]
            progress = read(ref / "source-observed-progress.json")
            partial = ref / "source-full-v8-pattern-stdout.partial.jsonl"
            assert partial.stat().st_size == progress["member_bytes"] == 4096
            assert sha(partial) == row["stdout_sha256"] == progress["member_sha256"]
            assert len(progress["complete_markers"]) == 11 and progress["truncated_final_marker"]["line"] == 975
    checks["genuine_successful_L8_68_reports_and_failed_V8_165_reports"] = "PASS"
    checks["artifact_bound_partial_stdout_11_complete_markers_truncated_twelfth_and_oom"] = "PASS"
    spec = importlib.util.spec_from_file_location("post12_preflight",packet/"run_hosted.py")
    rt = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rt)
    req = rt.request(packet)
    modules = req["modules"]
    assert req["packet_kind"] == KIND and req["packet_revision"] == 1
    assert req["diagnostic_only"] and req["new_mathematical_credit"] == 0 and not req["full_pattern_module_checked"]
    assert (req["full_pattern_reports_still_required"],req["full_bridge_reports_still_required"]) == (26,191)
    assert req["source_manifest_sha256"] == SOURCE_MANIFEST
    assert req["previous_dependency_receipt"]["sha256"] == L8_RAW and req["previous_full_failure"]["sha256"] == V8_RAW
    assert [m["name"] for m in modules] == [m["name"] for m in prior["modules"]] + NAMES
    assert [len(m["declarations"]) for m in modules] == [23,37,8,2,1,1,1]
    for old, current in zip(prior["modules"], modules[:3], strict=True):
        assert (baseline/old["source"]).read_bytes() == (packet/current["source"]).read_bytes()
        assert old["declarations"] == current["declarations"]
    full = (ref/"full-Pattern.lean").read_bytes()
    con = read(ref/"source-slice-construction.json")
    assert hashlib.sha256(full).hexdigest() == con["full_source_sha256"] == "cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265"
    for m, name, shorts, h, record in zip(modules[3:],NAMES,SHORT,HASHES,con["modules"],strict=True):
        assert record["module"] == m["name"] == name
        f = packet / m["source"]
        assert sha(f) == m["sha256"] == h and f.read_bytes() == (source/f.name).read_bytes()
        assert m["declarations"] == record["report_names"] == ["Packing35."+name+"."+n for n in shorts]
        assert m["imports"] == m["local_imports"] == ["PatternPrefixLReview"]
        parts = []
        for seg in record["segments"]:
            piece = full[seg["start_byte"]:seg["end_byte_exclusive"]]
            assert len(piece) == seg["bytes"] and hashlib.sha256(piece).hexdigest() == seg["sha256"]
            parts.append(piece)
        assert record["preamble_utf8"].encode()+b"".join(parts)+record["suffix_utf8"].encode() == f.read_bytes()
    assert req["independent_source_review_sha256"] == sha(ref / "source-SOURCE_REVIEW.json")
    assert rt.audit_source(req) == (review / "A214294IndependentHelperAudit.lean").read_text()
    checks["accepted_dependency_source_bytes_and_all_73_qualified_audit_names"] = "PASS"
    checks["each_independent_slice_reconstructed_from_original_segments_with_unchanged_bodies"] = "PASS"
    assert (packet/"run_hosted.py").read_text() == driver((baseline/"run_hosted.py").read_text(),modules)
    assert (packet/"run_hosted.sh").read_bytes() == (baseline/"run_hosted.sh").read_bytes()
    assert (packet/"replay.yml").read_text() == workflow((baseline/"replay.yml").read_text())
    for f,n in [("run_hosted.py","runtime-changes.diff"),("replay.yml","workflow-changes.diff")]:
        before,after = baseline/f, packet/f
        delta = "".join(difflib.unified_diff(before.read_text().splitlines(True),after.read_text().splitlines(True),
                              fromfile=BASE+"/"+f,tofile=PACKET+"/"+f))
        assert (review/n).read_text() == delta
    assert rt.ORIGINAL_MODULES == ["Geometry35"] and (rt.COMPILE_SECONDS, rt.AUDIT_SECONDS) == (1500,180)
    assert list(rt.MODULE_SECONDS.values()) == [480,300,180,180,180,180,180]
    assert (rt.DEPENDENCY_THEOREM_COUNT,rt.NEW_THEOREM_COUNT,rt.THEOREM_COUNT) == (68,5,73)
    assert req["resource_policy"] == dict(prior["resource_policy"],module_seconds=rt.MODULE_SECONDS)
    checks["entire_driver_and_shell_preserved_except_explicit_configuration_and_scope"] = "PASS"
    flow = yaml.load((packet/"replay.yml").read_text(),Loader=yaml.BaseLoader)
    pub = req["publication"]
    assert pub == dict(prior["publication"],remote_packet=prior["publication"]["remote_packet"].replace(BASE,PACKET))
    assert flow["name"] == pub["workflow_name"] and flow["concurrency"]["group"] == pub["concurrency_group"]
    assert flow["permissions"] == {"contents":"read"} and flow["on"]["push"]["branches"] == [pub["branch"]]
    paths = ["run_hosted.py","run_hosted.sh","helper-request.json"]+[m["source"] for m in modules]+["reference/pinned-statement.lean","reference/lake-manifest.json"]
    assert flow["on"]["push"]["paths"] == [pub["workflow_path"]]+[pub["remote_packet"]+"/"+f for f in paths]
    assert not any(f.is_file() and f.suffix in {".zip",".gz",".zst"} for f in packet.rglob("*"))
    checks["same_owned_workflow_group_13_exact_paths_and_unchanged_failure_preserving_finalizer"] = "PASS"
    return {"status":"STATIC_PASS_UNCOMPILED_DIAGNOSTIC","checks":checks,"packet_kind":KIND,"packet_revision":1,
            "module_count":7,"total_theorem_count":73,"new_theorem_count":5,"dependency_theorem_count":68,
            "request_sha256":sha(packet/"helper-request.json"),"driver_sha256":sha(packet/"run_hosted.py"),
            "workflow_sha256":sha(packet/"replay.yml"),"diagnostic_only":True,"new_mathematical_credit":0,
            "full_pattern_module_checked":False,"full_pattern_reports_still_required":26,"full_bridge_reports_still_required":191,
            "manifest_checked":manifest(packet) if sealed else None,"kernel_checked":False,"lean_executed":False,
            "official_checked":False,"full_root_accepted":False,"publication_ready":False}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet",type=Path,default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output",type=Path)
    parser.add_argument("--check-manifest",action="store_true")
    args=parser.parse_args()
    result=json.dumps(verify(args.packet.resolve(),args.check_manifest),indent=2)+"\n"
    if args.output:
        args.output.write_text(result)
    print(result,end="")
