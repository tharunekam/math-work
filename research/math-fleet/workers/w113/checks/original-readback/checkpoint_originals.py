"""Prepare immutable individual original checker ZIPs and their source-bound receipt records."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil

from read_original_progress import collect
import read_official_lanes as early
import read_replacement_lanes as regional

BASELINE = {15928941076, 15929411641, 15929451456, 15928263238, 15929450987, 15928222734}


def stage(results, cache, output, seen):
    fresh = [r for r in results["receipts"] if r["artifact"]["id"] not in seen]
    paths = []
    decisions = []
    for row in fresh:
        cell, part, artifact = row["region"], row["lane"], row["artifact"]
        artifact_id = artifact["id"]
        name = f"C{cell:02d}-lane{part:02d}-{artifact_id}"
        archive = cache / (str(artifact_id) + ".zip")
        assert archive.stat().st_size == artifact["size_in_bytes"]
        with archive.open("rb") as original:
            assert (
                "sha256:" + hashlib.file_digest(original, "sha256").hexdigest()
                == artifact["digest"]
            )
        source_commit = early.PACKAGE if cell == 0 else regional.HEAD
        receipt = {
            "run": early.RUN if cell == 0 else regional.RUN,
            "producer_commit": early.HEAD if cell == 0 else regional.HEAD,
            "source_commit": source_commit,
            "original_archive_sha256": regional.PIN[cell],
            "original_checker": early.CHECKER,
            "formal_conjectures": early.FORMAL,
            "original_checker_tools_sha256": regional.TOOLS,
            **row,
        }
        report = output / (name + ".json")
        copied_zip = output / (name + ".zip")
        report.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
        shutil.copyfile(archive, copied_zip)
        paths.extend([report.name, copied_zip.name])
        decisions.extend(row["decisions"])
    return {
        "new_artifacts": len(fresh),
        "paths": paths,
        "new_physical_target_count": len(decisions),
        "new_accepted": sum(t["decision"] == "accepted" for t in decisions),
        "new_nonpositive": [t for t in decisions if t["decision"] != "accepted"],
        "new_artifact_ids": [r["artifact"]["id"] for r in fresh],
        "original_accepted_by_region": results["regions"],
        "accepted_physical_targets": results["decisions"].get("accepted", 0),
        "accepted_all_original_targets_with_upper_and_C12": 26
        + results["decisions"].get("accepted", 0),
        "complete_original_target_family": 654,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("repository", type=Path)
    parser.add_argument("cache", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seen-artifacts", type=int, nargs="*", default=[])
    parser.add_argument("--metadata-json", type=Path)
    a = parser.parse_args()
    a.output.mkdir(exist_ok=True, parents=True)
    metadata = None
    if a.metadata_json:
        metadata = {
            int(run): arts for run, arts in json.loads(a.metadata_json.read_bytes()).items()
        }
    results = collect(a.repository, a.cache, [0, 4, 8], metadata)
    summary = stage(results, a.cache, a.output, BASELINE | set(a.seen_artifacts))
    (a.output / "stage-summary.json").write_text(
        json.dumps(summary, sort_keys=True, indent=2) + "\n"
    )
    print(json.dumps(summary))
