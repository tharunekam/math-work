#!/usr/bin/env python3
"""Prepare the separately sealed 7/73 Pattern post-12 diagnostic as exact Git tree inputs."""
import argparse
import json
from pathlib import Path, PurePosixPath
import re
from tempfile import TemporaryDirectory
import yaml
from prepare_bridge_update import ROOT, PREFIX, frozen, meta, encoded

PACKET = "hosted-lean-pattern-post12-v1"
SOURCE = "c3333-pattern-post12-diagnostic-v1"
SOURCE_PIN = "2b43b0c979e158f61c134d524487347bbfce770c7ae6803f95eacb270e5bb04d"
BASE = "hosted-lean-pattern-symbolic-prefix-v2"
L_RAW = "dddecee91dfdaa2a8e97f8655f7be8aeb190f5fe220df9021296332aa161a7af"
FAILED_RAW = "e230711061973c2e2da6a110687f53b4fb8adf89d335e0c1dbd120d1d242f6e4"
WORKFLOW = ".github/workflows/c3333-pattern-prefix.yml"
CLOSING = "PATTERN-POST12-V1-CLOSING-REVIEW.json"
BUILDER = "prepare_pattern_post12_launch.py"
RESULT = "prepare_pattern_post12_completed_results.py"


def actual(run_id, pin, expected_commit):
    folder = ROOT / "bridge-observations" / str(run_id)
    raw = (folder / "recovered/research-helper-receipt.json").read_bytes()
    read = lambda name: json.loads((folder / name).read_bytes())
    receipt = json.loads(raw)
    recovery = read("recovered/receipt-readback.json")
    integrity = read("artifact-integrity.json")
    identity = read("expected-identity.json")
    assert meta(raw)["sha256"] == pin == recovery["receipt_sha256"] == integrity["raw_receipt_sha256"]
    assert receipt["evidence_commit"] == recovery["commit"] == integrity["commit"] == expected_commit
    assert recovery["run_id"] == integrity["run_id"] == identity["run_id"] == run_id
    assert recovery["job_id"] == identity["job_id"] and recovery["expected_identity"] == identity
    assert integrity["integrity_passed"] and integrity["exact_console_receipt_matches_artifact"]
    assert integrity["compile_ledger_exactly_matches"] and integrity["all_source_and_stdout_stderr_hashes_match"]
    return receipt, recovery, integrity


def preflight(packet_pin):
    assert re.fullmatch(r"[0-9a-f]{64}",packet_pin)
    packet, source = frozen(PACKET,packet_pin), frozen(SOURCE,SOURCE_PIN)
    closing = json.loads((ROOT / CLOSING).read_bytes())
    assert closing["closing_review_passed"] is True and closing["packet_manifest_sha256"] == packet_pin
    assert closing["source_manifest_sha256"] == SOURCE_PIN
    assert closing["launch_builder"]["sha256"] == meta((ROOT / BUILDER).read_bytes())["sha256"]
    assert closing["result_builder"]["sha256"] == meta((ROOT / RESULT).read_bytes())["sha256"]
    req = json.loads(packet["helper-request.json"])
    prior_file = ROOT / BASE / "helper-request.json"
    old = json.loads(prior_file.read_bytes())
    assert req["packet_kind"] == "hosted_pattern_post12" and req["packet_revision"] == 1
    assert req["diagnostic_only"] and req["full_pattern_module_checked"] is False
    assert req["pins"] == old["pins"] and req["publication"]["workflow_path"] == WORKFLOW
    assert (req["total_theorem_count"], req["dependency_theorem_count"], req["new_theorem_count"]) == (73,68,5)
    assert all(req[k] is False for k in ["hosted_job_started","official_checked","full_root_accepted","publication_ready"])
    modules = req["modules"]
    names = [name for m in modules for name in m["declarations"]]
    manifest = json.loads(source["MANIFEST.json"])
    assert len(modules) == 7 and len(names) == len(set(names)) == 73
    assert [len(m["declarations"]) for m in modules] == [23,37,8,2,1,1,1]
    assert [m["name"] for m in modules] == [m["name"] for m in old["modules"]] + [m["name"] for m in manifest["modules"]]
    assert [n for m in modules[3:] for n in m["declarations"]] == manifest["all_theorems"]
    checked, recovery, integrity = actual(47296906916,L_RAW,"bb287f39c9347eebc77febb8d43ddbe2cc3eb8dd")
    assert checked["helper_check_passed"] and checked["diagnostic_audit_scope"] == "all_modules"
    assert recovery["passed"] and len(recovery["gates"]) == 23 and all(v is True for v in recovery["gates"].values())
    assert integrity["hosted_helper_check_passed"] and integrity["axiom_report_count"] == 68
    assert checked["request_sha256"] == meta(prior_file.read_bytes())["sha256"]
    for m,orig,row in zip(modules[:3],old["modules"],checked["compile_ledger"]["modules"],strict=True):
        assert m["declarations"] == orig["declarations"] and m["imports"] == orig["imports"]
        assert row["kernel_compile_success"] and row["module"] == m["name"]
        assert meta(packet[m["source"]])["sha256"] == m["sha256"] == row["source_sha256"] == orig["sha256"]
        assert packet[m["source"]] == (ROOT / BASE / orig["source"]).read_bytes()
    assert set(checked["axioms"]) == set(names[:68])
    assert all(set(ax) <= {"propext","Classical.choice","Quot.sound"} for ax in checked["axioms"].values())
    before, _, integrity = actual(47299524934,FAILED_RAW,"5d80d86357ac81bd4b15231e8609662e3b171780")
    assert before["helper_check_passed"] is False and integrity["hosted_helper_check_passed"] is False
    assert before["diagnostic_audit_scope"] == "successful_modules_only" and before["observed_axiom_report_count"] == 165
    row = before["compile_ledger"]["modules"][-1]
    assert row["module"] == "PatternNormalization35Review" and row["exit_code"] == -9 and row["stopped_for"] is None
    assert "oom_kill 0\n" in row["cgroup_memory_events_before"] and "oom_kill 1\n" in row["cgroup_memory_events_after"]
    output = source["full-v8-pattern-stdout.partial.jsonl"]
    assert len(output) == 4096 and meta(output)["sha256"] == row["stdout_sha256"]
    assert b"pattern_card" in output.splitlines()[-1] and b'"line":975' in output.splitlines()[-1]
    full = (ROOT / "hosted-lean-bridges-v8/derived/PatternNormalization35Review.lean").read_bytes()
    specs = json.loads(source["slice-construction.json"])
    assert meta(full)["sha256"] == specs["full_source_sha256"] == row["source_sha256"]
    for m,slice_row in zip(modules[3:],specs["modules"],strict=True):
        parts = [full[s["start_byte"]:s["end_byte_exclusive"]] for s in slice_row["segments"]]
        for data,seg in zip(parts,slice_row["segments"],strict=True):
            assert meta(data)["sha256"] == seg["sha256"]
        rebuilt = slice_row["preamble_utf8"].encode() + b"".join(parts) + slice_row["suffix_utf8"].encode()
        assert rebuilt == source[slice_row["source"]] == packet[m["source"]]
        assert m["sha256"] == meta(rebuilt)["sha256"] == slice_row["source_sha256"]
        assert m["imports"] == m["local_imports"] == ["PatternPrefixLReview"] and m["declarations"] == slice_row["report_names"]
    wf = yaml.load(packet["replay.yml"].decode(),Loader=yaml.BaseLoader)
    remote = PREFIX + "/" + PACKET
    assert req["publication"]["remote_packet"] == remote
    paths = ["run_hosted.py","run_hosted.sh","helper-request.json"]+[m["source"] for m in modules]+["reference/pinned-statement.lean","reference/lake-manifest.json"]
    assert wf["on"]["push"]["paths"] == [WORKFLOW] + [remote + "/" + path for path in paths]
    assert wf["name"] == "C3333 Pattern prefix diagnostics" and wf["concurrency"]["group"] == "c3333-pattern-prefix-53e3f53c6189"
    return packet,source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parent",required=True)
    parser.add_argument("--packet-manifest-sha256",required=True)
    parser.add_argument("--check-only",action="store_true")
    args = parser.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}",args.parent)
    packet,source = preflight(args.packet_manifest_sha256)
    summary = {"parent_expected":args.parent,"packet_manifest_sha256":args.packet_manifest_sha256,
               "source_manifest_sha256":SOURCE_PIN,"required_modules":7,"required_reports":73,
               "diagnostic_only":True,"new_mathematical_credit":0}
    if args.check_only:
        print(json.dumps({**summary,"preflight_passed":True,"outputs_written":False},indent=2))
        return
    folder,transport = ROOT / "pattern-post12-launch-v1", ROOT / "pattern-post12-transport-v1"
    assert not folder.exists() and not transport.exists(),"Refusing to replace prepared outputs"
    update = PREFIX + "/updates/pattern-post12-v1"
    payload = {}
    def add(path,data):
        rel = PurePosixPath(path)
        assert not rel.is_absolute() and ".." not in rel.parts and path not in payload
        assert (path == WORKFLOW or path.startswith(PREFIX+"/")) and not path.endswith((".zip",".gz"))
        assert not re.search(r"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}",data.decode())
        payload[path] = data
    for name,data in packet.items():
        add(PREFIX+"/"+PACKET+"/"+name,data)
    add(WORKFLOW,packet["replay.yml"])
    for name,data in source.items():
        add(update+"/source/"+name,data)
    for name in [BUILDER,RESULT,"prepare_bridge_update.py",CLOSING]:
        add(update+"/"+name,(ROOT/name).read_bytes())
    add(update+"/STATUS.json",encoded({**summary,"kind":"separate_post12_source_environment_and_performance_checks",
        "previous_v8_run":47299524934,"previous_v8_receipt":FAILED_RAW,"accepted_L8_run":47296906916,
        "accepted_L8_receipt":L_RAW,"full_pattern_reports_still_required":26,"full_bridge_reports_still_required":191,
        "full_pattern_module_checked":False,"new_hosted_result_observed":False,"helper_check_passed":False,
        "official_checked":False,"full_root_accepted":False,"publication_ready":False}))
    manifest_path = update+"/MANIFEST.json"
    add(manifest_path,encoded({"parent_expected":args.parent,"files":[{"path":n,**meta(d)} for n,d in sorted(payload.items())],
        "self_excluded":manifest_path,"workflow_replacement_only":WORKFLOW,"all_nonworkflow_paths_new":True}))
    with TemporaryDirectory(dir=ROOT,prefix="post12-assembly-") as tmp:
        staged,chunks_dir = Path(tmp)/"launch",Path(tmp)/"transport"
        chunks_dir.mkdir()
        entries,expected = [],[]
        for path,data in sorted(payload.items()):
            f = staged/path
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(data)
            entries.append({"path":path,"mode":"100644","type":"blob","content":data.decode()})
            expected.append({"path":path,"mode":"100644","type":"blob",**meta(data)})
        contents = json.dumps(entries,ensure_ascii=False)
        chunks = []
        for i,start in enumerate(range(0,len(contents),500000)):
            name = f"tree-text-{i:03d}.jsonpart"
            (chunks_dir/name).write_text(contents[start:start+500000])
            chunks.append(name)
        summary.update(entries=len(entries),text_entries=len(entries),text_chunks=chunks,blobs=[],
                       bytes=sum(m["bytes"] for m in expected),manifest_sha256=meta(payload[manifest_path])["sha256"],
                       workflow_replacement_only=WORKFLOW,all_nonworkflow_paths_new=True)
        (chunks_dir/"index.json").write_bytes(encoded(summary))
        (chunks_dir/"readback-expected.json").write_bytes(encoded(expected))
        assert not folder.exists() and not transport.exists()
        staged.rename(folder)
        try:
            chunks_dir.rename(transport)
        except OSError:
            folder.rename(staged)
            raise
    print(json.dumps({k:v for k,v in summary.items() if k!="text_chunks"},indent=2))


if __name__ == "__main__":
    main()
