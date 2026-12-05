"""Reconstruct one complete upstream-sized region from the original independently checked files."""
import argparse
import hashlib
import json
from pathlib import Path

from audit_one_original import transient_repository
import read_official_lanes as early
from read_original_progress import collect
import read_replacement_lanes as regional

EXPECTED = {0: (392, 98), 4: (82, 8), 8: (154, 12)}


def tuple_digest(rows):
    compact = json.dumps(rows, separators=(",", ":")).encode()
    return hashlib.sha256(compact).hexdigest()


def complete_region(region, repository, cache, metadata=None):
    file_count, lane_count = EXPECTED[region]
    data = collect(repository, cache, [region], metadata)
    receipts = data["receipts"]
    assert data["decisions"] == {"accepted": file_count}
    assert data["accepted_proofs"] + data["accepted_reductions"] == file_count
    assert [row["lane"] for row in receipts] == list(range(lane_count))
    lane_index = []
    rows = []
    for receipt in receipts:
        lane, artifact = receipt["lane"], receipt["artifact"]
        results = []
        for row in receipt["decisions"]:
            assert row["decision"] == "accepted" and row["exit"] == 0
            command = row["command"]
            if isinstance(command, str):
                command = command.split()
            assert command[:3] == ["bash", "tools/check.sh", row["path"]]
            results.append((row["path"], row["source_sha256"], row["verdict_sha256"], row["lint_sha256"]))
        rows.extend(results)
        if region == 4 and lane < 6:
            raw = "checks/C04-official-six-original-zips.tar.xz"
        else:
            raw = f'checks/physical-originals/C{region:02d}-lane{lane:02d}-{artifact["id"]}.zip'
        lane_index.append({
            "lane": lane, "accepted_targets": len(results), "original_artifact": artifact,
            "durable_original": raw, "ordered_source_and_verdict_digest": tuple_digest(results),
        })
    assert len(rows) == len({r[0] for r in rows}) == file_count
    return {
        "region": f"C{region:02d}",
        "official_run": early.RUN if region == 0 else regional.RUN,
        "head": early.HEAD if region == 0 else regional.HEAD,
        "upstream": early.CHECKER, "formal": early.FORMAL,
        "checker_tool_sha256": regional.TOOLS,
        "registered_source_archive_sha256": regional.PIN[region],
        "archive_source_tar_members": data["hash_checked_source_tar_members"][region],
        "original_obligation_count": file_count, "accepted_original_obligations": file_count,
        "accepted_proofs": data["accepted_proofs"], "accepted_reductions": data["accepted_reductions"],
        "all_exit_codes_zero": True, "all_original_static_lints_passed": True,
        "all_original_verdicts_accepted": True, "all_source_bytes_rehashed": True,
        "source_path_sha256_original_verdict_sha256_lint_sha256_tuple_digest": tuple_digest(sorted(rows)),
        "tuple_digest_encoding": "JSON array of path/source/verdict/lint SHA256 quadruples, sorted by full source path, compact ASCII JSON separators comma and colon, without final newline",
        "original_lanes": lane_index,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("region", type=int, choices=EXPECTED)
    for key in ("repository", "scratch_repository", "cache", "output"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--recorded-metadata", type=Path, help="An authenticated original Actions artifact list for this region’s producer.")
    a = parser.parse_args()
    repository = transient_repository(a.repository, a.scratch_repository)
    metadata = None
    if a.recorded_metadata:
        run = early.RUN if a.region == 0 else regional.RUN
        metadata = {run: json.loads(a.recorded_metadata.read_bytes())}
    data = complete_region(a.region, repository, a.cache, metadata)
    a.output.parent.mkdir(parents=True, exist_ok=True)
    a.output.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    print(data["accepted_original_obligations"], data["source_path_sha256_original_verdict_sha256_lint_sha256_tuple_digest"])
