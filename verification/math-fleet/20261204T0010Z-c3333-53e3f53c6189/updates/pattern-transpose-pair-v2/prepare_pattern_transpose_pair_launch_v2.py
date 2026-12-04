#!/usr/bin/env python3
"""Build the text-only four-module Pattern transpose repair diagnostic after local preflight."""
import argparse
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import sys
from tempfile import TemporaryDirectory
from prepare_bridge_update import ROOT, PREFIX, encoded, frozen, meta

sys.dont_write_bytecode = True
PACKET = "hosted-lean-pattern-transpose-pair-v2"
SOURCE = "c3333-pattern-adjacent-pair-fallback-v2"
PACKET_PIN = "62de6ba4051b0ae81ab4e433d74888d5069ec51f13ca30de29ef123b93569122"
SOURCE_PIN = "f90a64ab678d01dcdf386bc22b009de895af463a956b220273f0d56e3ce9d2dc"
SLICE_PIN = "f5f1747b8314eef11d0ef964c3895b0656c3154ac4679f22ef944e87f38ecea1"
FULL_PIN = "8f147b0d4d837f4aff8799b794325ee59729f0a0352822edb9c6860d00dc506d"
L_RAW = "dddecee91dfdaa2a8e97f8655f7be8aeb190f5fe220df9021296332aa161a7af"
FAIL_RAW = "e16ecfd16baf971ff6be564b061090f28a96af1d1d3b64d1ea0cd2ce00b20bf4"
WORKFLOW = ".github/workflows/c3333-pattern-prefix.yml"
BUILDER = "prepare_pattern_transpose_pair_launch_v2.py"
RESULT = "prepare_pattern_transpose_pair_v2_completed_results.py"
RESULT_PIN = "27fcc8cdb6cb08bfd27407537c7aa65dc52aa49d4d7a9b9faab0a3b80f0967d6"
CLOSING = "PATTERN-TRANSPOSE-PAIR-V2-CLOSING-REVIEW.json"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parent",required=True)
    parser.add_argument("--packet-manifest-sha256",required=True)
    parser.add_argument("--check-only",action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Launch preflight requires Python assertions enabled.")
    assert re.fullmatch(r"[0-9a-f]{40}",args.parent) and args.packet_manifest_sha256 == PACKET_PIN
    packet, source = frozen(PACKET, PACKET_PIN), frozen(SOURCE, SOURCE_PIN)
    closing = json.loads((ROOT/CLOSING).read_bytes())
    assert closing["closing_review_passed"] is True
    assert closing["packet_manifest_sha256"] == PACKET_PIN and closing["source_manifest_sha256"] == SOURCE_PIN
    assert closing["launch_builder"]["sha256"] == meta((ROOT/BUILDER).read_bytes())["sha256"]
    assert closing["result_builder"]["sha256"] == meta((ROOT/RESULT).read_bytes())["sha256"] == RESULT_PIN

    # The sealed preflight checks every consumed baseline file, both genuine
    # receipts and recovery/ZIP integrity, the full source delta and every audit name.
    spec = importlib.util.spec_from_file_location("sealed_transpose_pair_check",ROOT/PACKET/"review/static_check.py")
    checked = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checked)
    review = checked.check()
    assert [review[k] for k in ("module_count","theorem_count","accepted_dependency_reports","new_diagnostic_reports")] == [4,69,68,1]
    assert review["new_mathematical_credit"] == 0 and review["source_kernel_checked"] is False
    request = json.loads(packet["helper-request.json"])
    assert request["repair_source_manifest_sha256"] == SOURCE_PIN
    assert request["previous_dependency_receipt"]["sha256"] == L_RAW
    assert request["previous_post12_failure"]["raw_receipt_sha256"] == FAIL_RAW
    assert request["publication"]["workflow_path"] == WORKFLOW and request["publication"]["remote_packet"] == PREFIX+"/"+PACKET
    assert request["packet_revision"] == 2
    assert request["previous_pair_failure"]["receipt_sha256"] == "150f0eca823be8cdcaaad63715fe1977eff8cd5dfd4098a536863d20e436aae6"
    assert request["previous_pair_failure"]["artifact_integrity_sha256"] == "160cb0854d529dcc8424a71eef2b724fb4796a991e2b7c420dee2b259337a5df"
    row = request["modules"][-1]
    assert row["name"] == "PatternTransposePairSliceReview" and row["sha256"] == SLICE_PIN
    assert packet[row["source"]] == source["PatternTransposePairSliceReview.lean"]
    assert meta(source["PatternNormalization35Review.lean"])["sha256"] == FULL_PIN
    assert "PatternNormalization35Review" not in [m["name"] for m in request["modules"]]
    summary = {"parent_expected":args.parent,"packet_manifest_sha256":PACKET_PIN,"source_manifest_sha256":SOURCE_PIN,
               "required_modules":4,"required_reports":69,"diagnostic_only":True,"new_mathematical_credit":0,
               "workflow_replacement_only":WORKFLOW,"all_nonworkflow_paths_new":True}
    if args.check_only:
        print(json.dumps({**summary,"preflight_passed":True,"outputs_written":False},indent=2))
        return
    folder,transport = ROOT / "pattern-transpose-pair-launch-v2", ROOT / "pattern-transpose-pair-transport-v2"
    assert not folder.exists() and not transport.exists(),"Refusing to replace prepared outputs"
    update = PREFIX + "/updates/pattern-transpose-pair-v2"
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
    add(update+"/STATUS.json",encoded({**summary,"kind":"adjacent_pair_transpose_diagnostic",
        "accepted_dependency_run":47296906916,"accepted_dependency_receipt":L_RAW,
        "previous_failed_run":47302215644,"previous_failed_receipt":FAIL_RAW,
        "previous_pair_run":47304422226,"previous_pair_failure":request["previous_pair_failure"],
        "previous_observed_reports":72,"previous_requested_reports":73,
        "original_transpose_exit_code":-9,"original_transpose_oom_kill_increment":1,
        "slice_sha256":SLICE_PIN,"source_candidate_sha256":FULL_PIN,
        "source_candidate_imported":False,"full_pattern_reports_still_required":26,
        "full_bridge_reports_still_required":191,"full_pattern_module_checked":False,
        "new_hosted_result_observed":False,"helper_check_passed":False,
        "official_checked":False,"full_root_accepted":False,"publication_ready":False}))
    manifest_path = update+"/MANIFEST.json"
    add(manifest_path,encoded({"parent_expected":args.parent,"files":[{"path":n,**meta(d)} for n,d in sorted(payload.items())],
        "self_excluded":manifest_path,"workflow_replacement_only":WORKFLOW,"all_nonworkflow_paths_new":True}))
    with TemporaryDirectory(dir=ROOT,prefix="transpose-pair-assembly-") as tmp:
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
