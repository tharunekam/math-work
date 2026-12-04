#!/usr/bin/env python3
"""Prepare a text-only launch for the ten-module block semantics and family composition check."""
import argparse
import importlib.util
import json
from pathlib import PurePosixPath
import re
import sys
from tempfile import TemporaryDirectory
from prepare_bridge_update import ROOT, PREFIX, encoded, frozen, meta

sys.dont_write_bytecode = True
PACKET = "hosted-lean-counter-semantics-v1"
PACKET_PIN = "6dbc73059cc4c8d729509a1d12ffd07dd01794869354131ccbe125af35866e5d"
SOURCE_PINS = {
    "c3333-counter-block-semantics-v1":"e1c1811bd9b2445171bfec82259fcf204192c648a1209218dd6af21be4e66319",
    "c3333-counter-composition-v1":"b429f0719ccecdaac0cf4613cfe4b29e7455afecd0795853c07febe741c5c0ae",
}
WORKFLOW = ".github/workflows/c3333-counter-semantics.yml"
CLOSING = "COUNTER-SEMANTICS-V1-CLOSING-REVIEW.json"
RESULT_BUILDER = "prepare_counter_semantics_completed_results.py"
LAUNCH_BUILDER = "prepare_counter_semantics_launch.py"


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
    sources = {folder:frozen(folder, pin) for folder,pin in SOURCE_PINS.items()}
    closing = json.loads((ROOT / CLOSING).read_bytes())
    assert closing["closing_review_passed"] is True
    assert closing["packet_manifest_sha256"] == PACKET_PIN and closing["source_manifest_sha256"] == SOURCE_PINS
    assert closing["launch_builder"]["sha256"] == meta((ROOT / LAUNCH_BUILDER).read_bytes())["sha256"]
    assert closing["result_builder"]["sha256"] == "aa5766f0cecf1516299a18410cb9c77960962e6ba09dd381033f7d47f84c9176"
    assert closing["result_builder"]["sha256"] == meta((ROOT / RESULT_BUILDER).read_bytes())["sha256"]

    # The sealed checker authenticates the complete 8/66 template result
    # and matches both additional sources, their peer reviews and exact audit names.
    spec = importlib.util.spec_from_file_location("sealed_counter_semantics_preflight", ROOT / PACKET / "review/static_check.py")
    checked = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checked)
    review = checked.verify()
    assert (review["required_modules"], review["required_reports"], review["dependency_reports"]) == (10, 71, 66)
    assert review["new_reports"] == 5 and review["kernel_checked"] is False
    request = json.loads(packet["helper-request.json"])
    assert request["source_manifest_sha256"] == SOURCE_PINS
    for module, folder in zip(request["modules"][-2:], SOURCE_PINS, strict=True):
        name = module["name"] + ".lean"
        assert packet[module["source"]] == sources[folder][name]
        assert module["sha256"] == meta(sources[folder][name])["sha256"]
    assert request["publication"]["workflow_path"] == WORKFLOW
    index = {"parent_expected":args.parent, "packet_manifest_sha256":PACKET_PIN, "source_manifest_sha256":SOURCE_PINS,
             "required_modules":10, "required_reports":71, "workflow_added":WORKFLOW, "intended_all_paths_new":True}
    if args.check_only:
        print(json.dumps({**index,"preflight_passed":True,"outputs_written":False}, indent=2))
        return

    folder = ROOT / "counter-semantics-launch-v1"
    transport = ROOT / "counter-semantics-transport-v1"
    assert not folder.exists() and not transport.exists(), "Refusing to replace prepared launch or transport"
    update = PREFIX + "/updates/counter-semantics-v1"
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
    for source_folder, files in sources.items():
        for path, data in files.items():
            add(update + "/sources/" + source_folder + "/" + path, data)
    for name in [LAUNCH_BUILDER, RESULT_BUILDER, "prepare_bridge_update.py", CLOSING]:
        add(update + "/" + name,(ROOT / name).read_bytes())
    add(update + "/STATUS.json", encoded({**index, "kind":"conditional_counter_block_semantics_check",
        "accepted_dependency_run":request["previous_dependency_receipt"], "accepted_dependency_modules":8,
        "accepted_dependency_reports":66, "block_semantics_reports":4, "abstract_family_composition_reports":1,
        "concrete_saved_CNF_slots_formalized":0, "concrete_lean_family_instances":0,
        "new_result_observed":False, "helper_check_passed":False, "official_checked":False,
        "full_root_accepted":False, "publication_ready":False, "state_control_or_target_lease_changed":False}))
    manifest_path = update + "/MANIFEST.json"
    add(manifest_path, encoded({"parent_expected":args.parent,"files":[{"path":n,**meta(d)} for n,d in sorted(payload.items())],
                                "self_excluded":manifest_path,"intended_all_paths_new":True}))
    with TemporaryDirectory(dir=ROOT, prefix="counter-semantics-assembly-") as tmp:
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
