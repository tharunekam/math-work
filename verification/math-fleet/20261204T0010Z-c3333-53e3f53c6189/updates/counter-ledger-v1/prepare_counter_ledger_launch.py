#!/usr/bin/env python3
"""Prepare a text-only launch for the six-module generic counter-ledger conservation check."""
import argparse
import importlib.util
import json
from pathlib import PurePosixPath
import re
import sys
from tempfile import TemporaryDirectory
from prepare_bridge_update import ROOT, PREFIX, encoded, frozen, meta

sys.dont_write_bytecode = True
PACKET = "hosted-lean-counter-ledger-v1"
SOURCE = "c3333-counter-ledger-generic-v1"
PACKET_PIN = "1369c2d64a6035babc249bc366116e2336063f314b5865e9ac08c063340f3ccb"
SOURCE_PIN = "cb8c32421a51e45e59943060c0a2a2357da7ab5074b525c35c05cf7da72dbae7"
WORKFLOW = ".github/workflows/c3333-counter-ledger.yml"
CLOSING = "COUNTER-LEDGER-V1-CLOSING-REVIEW.json"
RESULT_BUILDER = "prepare_counter_ledger_completed_results.py"
LAUNCH_BUILDER = "prepare_counter_ledger_launch.py"


def main():
    if not __debug__:
        raise RuntimeError("This launch preflight requires Python assertions enabled.")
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

    # The sealed checker authenticates Signed dependencies and the accepted Q0 runtime,
    # then compares the complete new driver and workflow against that runtime.
    spec = importlib.util.spec_from_file_location("sealed_counter_ledger_preflight", ROOT / PACKET / "review/static_check.py")
    checked = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checked)
    review = checked.validate()
    assert (review["required_modules"], review["required_reports"], review["dependency_reports"]) == (6, 56, 54)
    assert review["new_reports"] == 2 and review["kernel_checked"] is False
    request = json.loads(packet["helper-request.json"])
    last = request["modules"][-1]
    assert packet[last["source"]] == source["CounterLedgerConservation35Review.lean"]
    assert last["sha256"] == "bf734c2fe75a34f69e81c0afff1e8129c7bf4ef65242a83411f228dbb77178de"
    assert request["publication"]["workflow_path"] == WORKFLOW
    index = {"parent_expected":args.parent, "packet_manifest_sha256":PACKET_PIN, "source_manifest_sha256":SOURCE_PIN,
             "required_modules":6, "required_reports":56, "workflow_added":WORKFLOW, "intended_all_paths_new":True}
    if args.check_only:
        print(json.dumps({**index,"preflight_passed":True,"outputs_written":False}, indent=2))
        return

    folder = ROOT / "counter-ledger-launch-v1"
    transport = ROOT / "counter-ledger-transport-v1"
    assert not folder.exists() and not transport.exists(), "Refusing to replace prepared launch or transport"
    update = PREFIX + "/updates/counter-ledger-v1"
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
    add(update + "/STATUS.json", encoded({**index, "kind":"conditional_generic_counter_ledger_check",
        "accepted_dependency_run":request["previous_dependency_receipt"], "accepted_dependency_modules":5,
        "accepted_dependency_reports":54, "new_generic_conservation_reports":2, "concrete_counter_instances":0,
        "new_result_observed":False, "helper_check_passed":False, "official_checked":False,
        "full_root_accepted":False, "publication_ready":False, "state_control_or_target_lease_changed":False}))
    manifest_path = update + "/MANIFEST.json"
    add(manifest_path, encoded({"parent_expected":args.parent,"files":[{"path":n,**meta(d)} for n,d in sorted(payload.items())],
                                "self_excluded":manifest_path,"intended_all_paths_new":True}))
    with TemporaryDirectory(dir=ROOT, prefix="counter-ledger-assembly-") as tmp:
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
