#!/usr/bin/env python3
"""Archive an already downloaded hosted run and recheck its evidence bindings.

This script does not run Lean and does not replace the official target checker.
It verifies the ZIP digest, every internal checksum, the immutable event identity,
source/input hashes, and the captured Lean axiom reports before writing receipts.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath
import zipfile

import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, required=True)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--conclusion", choices=["success", "failure"], required=True)
    args = parser.parse_args()
    run = Path(__file__).resolve().parent.parent
    receipts = run / "receipts"
    data = args.zip.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    assert digest == args.sha256, "ZIP digest mismatch"
    with zipfile.ZipFile(args.zip) as archive:
        names = [info.filename for info in archive.infolist() if not info.is_dir()]
        assert len(names) == len(set(names)), "Duplicate archive paths"
        assert all(not PurePosixPath(name).is_absolute() and
                   ".." not in PurePosixPath(name).parts and "\\" not in name
                   for name in names), "Unsafe archive path"
        checks = {}
        for line in archive.read("SHA256SUMS").decode().splitlines():
            expected, name = line.split("  ", 1)
            assert name not in checks, "Duplicate checksum path"
            checks[name] = expected
            assert hashlib.sha256(archive.read(name)).hexdigest() == expected, name
        assert set(checks) == set(names) - {"SHA256SUMS"}, "Incomplete checksum inventory"
        summary = json.loads(archive.read("summary.json"))
        identity = summary["github"]
        assert identity["GITHUB_REPOSITORY"] == verify.REPOSITORY
        assert identity["GITHUB_REF"] == "refs/heads/" + verify.BRANCH
        assert identity["GITHUB_SHA"] == args.head
        assert identity["GITHUB_RUN_ID"] == str(args.run_id)
        assert not summary["official_checker_run"] and not summary["full_target_proved"]
        compact = []
        unique = set()
        for helper in summary["helpers"]:
            name = helper["path"]
            source = archive.read("sources/" + name)
            assert hashlib.sha256(source).hexdigest() == helper["source_sha256"], name
            command = helper.get("command")
            stdout = archive.read(command["stdout_path"]).decode() if command else ""
            stderr = archive.read(command["stderr_path"]).decode() if command else ""
            recomputed = None
            if command:
                payload = archive.read("audited-inputs/" + name)
                assert hashlib.sha256(payload).hexdigest() == helper["audited_input_sha256"]
                assert command["stdin_sha256"] == helper["audited_input_sha256"]
                prefix = source.decode()
                prefix += "" if prefix.endswith("\n") else "\n"
                expected = prefix + "\n#print \"" + helper["audit_marker"] + "\"\n"
                expected += "".join("#print axioms _root_." + d + "\n"
                                    for d in helper["declarations"])
                assert payload == expected.encode(), "Unexpected audited source payload"
                recomputed = verify.audit_stdout(stdout, helper["audit_marker"],
                                                helper["audit_marker_line"],
                                                helper["audit_report_lines"])
                assert recomputed == helper["audit"], "Captured audit result mismatch"
            accepted = (helper["status"] == "passed")
            if accepted:
                assert command and command["exit_code"] == 0 and not command["timed_out"]
                assert helper["source_hash_matches"] and helper["source_unchanged"]
                assert not helper["forbidden_source_tokens"] and recomputed["passed"]
                unique.update(helper["declarations"])
            current = run / name
            matches = current.is_file() and current.read_bytes() == source
            receipt = {
                "kind": "archived_hosted_research_helper",
                "run_id": args.run_id, "head_sha": args.head,
                "url": f"https://github.com/{verify.REPOSITORY}/actions/runs/{args.run_id}",
                "overall_conclusion": args.conclusion, "this_helper_passed": accepted,
                "official_checker_run": False, "full_target_complete": False,
                "pins": summary["requested_pins"],
                "lean_version": summary["lean_version_output"],
                "matches_current_source": matches, "helper": helper,
                "stdout": stdout, "stderr": stderr,
                "archive": f"hosted-research-{args.head[:7]}.zip",
            }
            target = receipts / f"hosted-{args.head[:7]}-{Path(name).stem}.json"
            verify.write_json(target, receipt)
            compact.append({"file": name, "passed": accepted,
                            "source_sha256": helper["source_sha256"],
                            "matches_current_source": matches,
                            "receipt": str(target.relative_to(run))})
        assert summary["passed"] == (not summary["setup_issues"] and
                                      all(item["passed"] for item in compact))
        assert (args.conclusion == "success") == summary["passed"]
    destination = receipts / f"hosted-research-{args.head[:7]}.zip"
    if destination != args.zip:
        destination.write_bytes(data)
    result = {
        "kind": "archived_hosted_research_run", "run_id": args.run_id,
        "head_sha": args.head, "conclusion": args.conclusion,
        "archive": destination.name, "archive_sha256": digest,
        "all_checksums_and_audit_bindings_verified": True,
        "distinct_accepted_public_theorems": len(unique), "helpers": compact,
        "official_checker_run": False, "full_target_complete": False,
        "archived_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    verify.write_json(receipts / f"hosted-research-{args.head[:7]}.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
