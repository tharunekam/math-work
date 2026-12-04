#!/usr/bin/env python3
"""Prepare a text-only launch for the exact 10-module q0_axis0 constructive extension."""
import argparse
import importlib.util
import json
from pathlib import PurePosixPath
import re
import sys
from tempfile import TemporaryDirectory
from prepare_bridge_update import ROOT, PREFIX, encoded, frozen, meta

sys.dont_write_bytecode = True
PACKET = "hosted-lean-q0-axis0-extension-v1"
SOURCE = "c3333-q0-axis0-extension-v1"
PACKET_PIN = "4c7efdbffc89544ed6ac2a3b95966a5d9f6a26b36bf15e6c49bd6b22f8866705"
SOURCE_PIN = "9fc8fb9e0215a2ec2428d4b8c1ed4d0c9bfcae90cf2397c27518e028f74ce86f"
WORKFLOW = ".github/workflows/c3333-q0-axis0-extension.yml"
CLOSING = "Q0-AXIS0-EXTENSION-V1-CLOSING-REVIEW.json"
RESULT_BUILDER = "prepare_q0_extension_completed_results.py"
LAUNCH_BUILDER = "prepare_q0_extension_launch.py"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parent", required=True, help="Exact verified current remote parent commit")
    parser.add_argument("--packet-manifest-sha256", required=True)
    parser.add_argument("--check-only", action="store_true", help="Check the local launch evidence without writing outputs")
    args = parser.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}", args.parent)
    assert args.packet_manifest_sha256 == PACKET_PIN
    packet = frozen(PACKET, PACKET_PIN)
    source = frozen(SOURCE, SOURCE_PIN)
    closing = json.loads((ROOT / CLOSING).read_bytes())
    assert closing["closing_review_passed"] is True
    assert closing["packet_manifest_sha256"] == PACKET_PIN and closing["source_manifest_sha256"] == SOURCE_PIN
    assert closing["launch_builder"]["sha256"] == meta((ROOT / LAUNCH_BUILDER).read_bytes())["sha256"]
    assert closing["result_builder"]["sha256"] == meta((ROOT / RESULT_BUILDER).read_bytes())["sha256"]

    # The sealed checker validates both pinned raw receipts, their completed run
    # and job identities, all 23 recovery gates, full artifact integrity and each
    # retained source and declaration. It also checks the complete runtime delta.
    spec = importlib.util.spec_from_file_location("sealed_q0_extension_preflight", ROOT / PACKET / "review/static_check.py")
    checked = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checked)
    review = checked.verify()
    assert (review["module_count"],review["theorem_count"],review["accepted_dependency_reports"]) == (10,102,97)
    assert review["new_pending_reports"] == 5 and review["lean_executed"] is False
    request = json.loads(packet["helper-request.json"])
    last = request["modules"][-1]
    assert packet[last["source"]] == source["Q0Axis0Extension35Review.lean"]
    assert last["sha256"] == "740bbd867424bd21cdb355d145f63d8c56953007f17b85a57ab55abc431f7958"
    assert request["publication"]["workflow_path"] == WORKFLOW
    index = {"parent_expected":args.parent, "packet_manifest_sha256":PACKET_PIN, "source_manifest_sha256":SOURCE_PIN,
             "required_modules":10, "required_reports":102, "workflow_added":WORKFLOW, "intended_all_paths_new":True}
    if args.check_only:
        print(json.dumps({**index,"preflight_passed":True,"outputs_written":False}, indent=2))
        return

    folder = ROOT / "q0-axis0-extension-launch-v1"
    transport = ROOT / "q0-axis0-extension-transport-v1"
    assert not folder.exists() and not transport.exists(), "Refusing to replace prepared launch or transport"
    update = PREFIX + "/updates/q0-axis0-extension-v1"
    payload = {}

    def add(path, data):
        rel = PurePosixPath(path)
        assert not rel.is_absolute() and ".." not in rel.parts and path not in payload
        assert path == WORKFLOW or path.startswith(PREFIX + "/")
        assert not path.endswith((".zip",".gz"))
        assert not re.search(r"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}", data.decode("utf-8"))
        payload[path] = data

    for path, data in packet.items():
        add(PREFIX + "/" + PACKET + "/" + path, data)
    add(WORKFLOW, packet["replay.yml"])
    for path, data in source.items():
        add(update + "/source/" + path, data)
    for name in [LAUNCH_BUILDER, RESULT_BUILDER, "prepare_bridge_update.py", CLOSING]:
        add(update + "/" + name,(ROOT / name).read_bytes())
    add(update + "/STATUS.json", encoded({**index, "kind":"q0_axis0_constructive_extension_check",
        "accepted_dependency_runs":request["accepted_dependency_runs"], "accepted_dependency_modules":9,
        "accepted_dependency_reports":97, "new_extension_reports":5, "gates":46, "old_ids_through":9408,
        "fresh_ids":[9409,9500], "clause_rows":[62339,62967], "signed_boundary_target":25,
        "new_result_observed":False, "helper_check_passed":False, "official_checked":False,
        "full_root_accepted":False, "publication_ready":False, "state_control_or_target_lease_changed":False}))
    manifest_path = update + "/MANIFEST.json"
    add(manifest_path, encoded({"parent_expected":args.parent,"files":[{"path":n,**meta(d)} for n,d in sorted(payload.items())],
                                "self_excluded":manifest_path,"intended_all_paths_new":True}))
    with TemporaryDirectory(dir=ROOT, prefix="q0-extension-assembly-") as tmp:
        from pathlib import Path
        staged = Path(tmp) / "launch"
        chunks_folder = Path(tmp) / "transport"
        chunks_folder.mkdir()
        entries, expected = [], []
        for path,data in sorted(payload.items()):
            output = staged / path
            output.parent.mkdir(parents=True,exist_ok=True)
            output.write_bytes(data)
            entries.append({"path":path,"mode":"100644","type":"blob","content":data.decode()})
            expected.append({"path":path,"mode":"100644","type":"blob",**meta(data)})
        serialized = json.dumps(entries,ensure_ascii=False)
        chunks = []
        for i,start in enumerate(range(0,len(serialized),500000)):
            name = f"tree-text-{i:03d}.jsonpart"
            (chunks_folder/name).write_text(serialized[start:start+500000])
            chunks.append(name)
        index.update(entries=len(entries),text_entries=len(entries),text_chunks=chunks,blobs=[],
                     bytes=sum(row["bytes"] for row in expected),manifest_sha256=meta(payload[manifest_path])["sha256"])
        (chunks_folder/"index.json").write_bytes(encoded(index))
        (chunks_folder/"readback-expected.json").write_bytes(encoded(expected))
        assert not folder.exists() and not transport.exists()
        staged.rename(folder)
        try:
            chunks_folder.rename(transport)
        except OSError:
            folder.rename(staged)
            raise
    print(json.dumps({k:v for k,v in index.items() if k!="text_chunks"},indent=2))


if __name__ == "__main__":
    main()
