#!/usr/bin/env python3
"""Freeze both pilot sources and the exact harness at an already committed tree.

Writes a request and an inactive selector draft only. It does not commit,
push, modify a workflow, or create active.json.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from common import binding, write_json

PREFIX = "verification/erdos128/session-1a4f/verification/"
LEAN_PREFIX = "lemmas/E128Session1a4f/"
COMMON = ["CompactSelection", "Compact.Algebra", "Compact.Capacity",
          "Compact.Half", "Compact.Certificate", "Compact.Tree"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--name", default="pilots-031-049")
    args = parser.parse_args()
    repo = args.repository.resolve()
    assert re.fullmatch(r"[0-9a-f]{40}", args.source_commit)
    assert re.fullmatch(r"[A-Za-z0-9_-]+", args.name)
    source_files = {}

    def bound_source(path):
        if path not in source_files:
            raw = subprocess.check_output(["git", "show", args.source_commit + ":" + path], cwd=repo)
            local = repo / path
            assert raw == local.read_bytes(), "Committed source differs from current reviewed bytes: " + path
            source_files[path] = dict(path=path, **binding(local))
        return source_files[path]

    for name in COMMON:
        bound_source(LEAN_PREFIX + name.replace(".", "/") + ".lean")
    for path in ["generic/check.py", "generic/common.py", "generic/pins.json", "generic/expected.lean",
                 "numeric/run.py", "hosted/pilot.expected.lean", "hosted/pilot-paths.json"]:
        bound_source(PREFIX + path)
    modules, audits = {}, []
    pilot_paths = []
    for tag in ["031", "049"]:
        relative = "verification/erdos128/session-1a4f/emit/pilots/Pilot" + tag + "/manifest.json"
        bound_source(relative)
        original = json.loads((repo / relative).read_bytes())
        for item in original["modules"]:
            info = bound_source(item["source"])
            assert info["sha256"] == item["sha256"]
            if item["module"] in modules:
                assert modules[item["module"]] == item
            modules[item["module"]] = item
        audits += original["audit_names"]
    contract = bound_source(PREFIX + "hosted/pilot.expected.lean")
    contract_module = "E128Session1a4f.Hosted.PilotExpected"
    modules[contract_module] = dict(module=contract_module, source=contract["path"], sha256=contract["sha256"])
    for tag in ["031", "049"]:
        audits += [contract_module + ".system" + tag + "_exact",
                   contract_module + ".checked" + tag + "_exact",
                   contract_module + ".conditional" + tag + "_exact"]
    pilot_paths = json.loads((HERE / "pilot-paths.json").read_bytes())
    assert [(x["pilot"], x["path"]) for x in pilot_paths] == [
        ("031", "0011001"), ("049", "0011111010001000")]
    packet_path = "verification/erdos128/session-1a4f/search/refined.json.gz"
    packet = dict(bound_source(packet_path))
    assert packet["sha256"] == "a91ad8d4d8c8203e6f89d1d5bba10e5c120f11b7fbec0782435cf10d96e1b294"
    decoded = gzip.decompress((repo / packet_path).read_bytes())
    packet["decoded_sha256"] = hashlib.sha256(decoded).hexdigest()
    packet["decoded_bytes"] = len(decoded)
    assert packet["decoded_sha256"] == "ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58"
    controls = []
    for filename in ["common.py", "prepare.py", "pins.json", "run_pilot.py", "control.py", "freeze.py"]:
        info = bound_source(PREFIX + "hosted/" + filename)
        controls.append({**info, "path": filename})
    request = dict(schema_version=1, kind="E128_D0_NUMERIC_PILOTS",
        status="SOURCE_FROZEN_PENDING_LEAN", session_id="sess-20261214-0603-1a4f",
        source_commit=args.source_commit, alpha="2/5", pins=binding(HERE / "pins.json"),
        source_files=sorted(source_files.values(), key=lambda x: x["path"]), control_files=controls,
        packet=packet, pilot_paths=pilot_paths,
        scope="Only two conditional numerical pilots; no full donor or registered theorem verdict",
        numeric_manifest=dict(status="TWO_PILOTS_PENDING_LEAN",
            scope="Two independently typed signed-path pilot leaves",
            modules=list(modules.values()), audit_imports=[contract_module], audit_names=audits))
    request_dir = HERE / "requests"
    request_dir.mkdir(exist_ok=True)
    target = request_dir / (args.name + ".json")
    if target.exists():
        assert json.loads(target.read_bytes()) == request, "Refuse to overwrite a different frozen request"
    else:
        write_json(target, request)
    selector = dict(request=str(target.relative_to(repo)), request_sha256=binding(target)["sha256"],
                    source_commit=args.source_commit)
    write_json(HERE / "active.draft.json", selector)
    print(json.dumps(dict(status="FROZEN_INACTIVE", selector=selector,
        files=len(source_files), modules=len(modules), named_audits=len(audits)), indent=2))


if __name__ == "__main__":
    main()
