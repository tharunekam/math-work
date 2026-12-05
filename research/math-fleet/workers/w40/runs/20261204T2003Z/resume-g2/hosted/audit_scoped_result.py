"""Independently audit a preserved upstream batch result and its external memory samples."""
import argparse
import gzip
import hashlib
import json
import re
from datetime import datetime
from pathlib import Path


def read_member(directory, filename):
    path = directory / filename
    if path.is_file():
        return path.read_bytes()
    return gzip.decompress((directory / (filename + ".gz")).read_bytes())


def read_json(directory, filename):
    return json.loads(read_member(directory, filename))


def submission_processes(sample):
    return [
        process
        for process in sample["lean"]
        if any(re.fullmatch(r"OMASubmission_\d+\.lean", Path(argument).name)
               for argument in process["arguments"])
    ]


def audit(directory):
    metadata = read_json(directory, "github-artifact.json")
    inputs = read_json(directory, "batch-input.json")
    request = inputs["request"]
    result = read_json(directory, "batch-result.json")
    for filename, digest in metadata["member_sha256"].items():
        if filename.endswith(".lean") or filename == "mathlib-cache.log":
            continue
        assert hashlib.sha256(read_member(directory, filename)).hexdigest() == digest, filename

    verdict = read_json(directory, "verdict.json")
    expanded = read_json(directory, "expanded-source.json")
    assert verdict == result["verdict"]
    assert inputs["diff"] == "A\t" + request["submission"]
    assert request["submission_sha256"] == expanded["sha256"]
    assert result["cap_marker"] and not result["uncapped_marker"]
    assert result["command"][:3] == ["bash", "tools/batch_check.sh", "commit"]
    assert result["command"][-1] == inputs["input_commit"]
    preflight = read_json(directory, "scope-preflight.json")["cgroup"]
    assert int(preflight["memory.max"]) == request["max_scope_bytes"]
    assert int(preflight["memory.swap.max"]) == request["max_scope_swap_bytes"]

    samples = [json.loads(line) for line in read_member(directory, "scope-samples.jsonl").splitlines() if line]
    guarded = [(sample, process) for sample in samples for process in submission_processes(sample)]
    assert guarded, "the guarded Lean process was not observed"
    process_ids = {process["pid"] for _, process in guarded}
    journal = read_json(directory, "kernel-oom-events.json")
    systemd = read_json(directory, "systemd-final.json")
    victims = set()
    for line in journal["matching_lines"]:
        match = re.search(r"task=lean,pid=(\d+)", line)
        if match:
            victims.add(int(match.group(1)))
    confirmed = victims & process_ids
    classifications = {
        "accepted": "UPSTREAM_CHECKER_ACCEPTED_EXACT_SUBMISSION",
        "rejected": "UPSTREAM_CHECKER_REJECTED_SUBMISSION",
        "fault": "CHECKER_FAULT_NO_DIAGNOSED_GUARDED_OOM",
    }
    classification = classifications[verdict["verdict"]]
    if confirmed:
        assert result["last_observed_memory_events"]["oom_kill"] > 0 or "Result=oom-kill" in systemd["stdout"]
        classification = "GUARDED_LEAN_KILLED_BY_MEMORY_CGROUP"
    if verdict["verdict"] == "accepted":
        assert verdict["ok"] and verdict["theorem"] == "OMA.solution"
        assert verdict["file"] == request["submission"]

    start = datetime.fromisoformat(samples[0]["utc"])
    step = max(1, len(samples) // 12)
    selected = sorted(set(range(0, len(samples), step)) | {len(samples) - 1})
    timeline = []
    for index in selected:
        sample = samples[index]
        counters = sample["counters"]
        timeline.append({
            "t": round((datetime.fromisoformat(sample["utc"]) - start).total_seconds(), 3),
            "charged_bytes": int(counters["memory.current"]),
            "peak_bytes": int(counters["memory.peak"]),
            "anonymous_bytes": counters["memory.stat"].get("anon"),
            "file_bytes": counters["memory.stat"].get("file"),
            "guarded_lean_rss_kib": [int(p["rss"].split()[0]) for p in submission_processes(sample)],
        })
    return {
        "run": metadata["run"], "job": metadata["job"], "workspace_commit": metadata["head_sha"],
        "upstream_base": inputs["main_at"], "input_commit": inputs["input_commit"],
        "source_path": request["submission"], "source_git_blob": inputs["input_blob"],
        "source_sha256": request["submission_sha256"], "source_bytes": request["submission_bytes"],
        "command": result["command"], "batch_process_exit": result["process_exit"],
        "official_verdict": verdict, "classification": classification, "scope": result["scope"],
        "elapsed_seconds": result["elapsed_seconds"], "charged_peak_bytes": result["max_observed_memory_peak_bytes"],
        "memory_events": result["last_observed_memory_events"], "guarded_process_ids": sorted(process_ids),
        "kernel_reported_lean_oom_pids": sorted(victims), "confirmed_guarded_oom_pids": sorted(confirmed),
        "journal": journal, "systemd": systemd, "first_guarded_utc": guarded[0][0]["utc"],
        "last_guarded_utc": guarded[-1][0]["utc"],
        "first_guarded_rss_kib": int(guarded[0][1]["rss"].split()[0]),
        "last_guarded_rss_kib": int(guarded[-1][1]["rss"].split()[0]),
        "sampled_peak_guarded_rss_kib": max(int(p["rss"].split()[0]) for _, p in guarded),
        "guarded_commands": sorted({tuple(p["arguments"]) for _, p in guarded}),
        "samples": len(samples), "timeline": timeline, "artifact_sha256": metadata["archive_sha256"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    report = audit(args.directory)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(report["classification"], report["official_verdict"]["verdict"], report["elapsed_seconds"],
          report["charged_peak_bytes"], report["sampled_peak_guarded_rss_kib"], report["samples"])
