"""Summarize an extracted official checker receipt without changing its files."""

import argparse
import json
import re
import signal
from pathlib import Path


def number(value):
    if isinstance(value, int) and not isinstance(value, bool):
        return value
    if isinstance(value, str) and value.isdecimal():
        return int(value)
    return None


def counters(samples, field):
    history = {}
    for sample in samples:
        for key, value in sample.get(field, {}).items():
            if number(value) is not None:
                history.setdefault(key, []).append(number(value))
    return {key: {"first": xs[0], "last": xs[-1],
                  "delta": xs[-1] - xs[0] if len(xs) >= 2 and all(a <= b for a, b in zip(xs, xs[1:])) else None}
            for key, xs in sorted(history.items())} or None


def summarize(folder):
    errors = []

    def parse(raw, name):
        try:
            value = json.loads(raw)
            if not isinstance(value, dict):
                raise ValueError("expected a JSON object")
            return value
        except (UnicodeDecodeError, ValueError) as error:
            errors.append(f"{name}: {error}")
            return {}

    def optional(name):
        path = folder / name
        return parse(path.read_bytes(), name) if path.is_file() else {}

    scope = optional("official-resource-scope.json")
    invocation = optional("official-check.invocation.json")
    end = optional("official-scope-end.json")
    result = optional("result.json")
    verdict = optional("verdict.json")
    monitor = folder / "official-check.resources.jsonl"
    samples = []
    if monitor.is_file():
        with monitor.open("rb") as stream:
            for line_number, line in enumerate(stream, 1):
                if line.strip():
                    sample = parse(line, f"{monitor.name}:{line_number}")
                    if sample.get("sample_error"):
                        errors.append(f"{monitor.name}:{line_number}: {sample['sample_error']}")
                    elif sample:
                        samples.append(sample)

    def maximum(field):
        return max((v for s in samples if (v := number(s.get(field))) is not None), default=None)

    def limits(field):
        return sorted({str(s[field]) for s in samples if s.get(field) is not None}) or None

    argv = scope.get("outer_argv") or []
    checker = scope.get("checker_argv") or []
    flags = argv[:argv.index("--")] if "--" in argv else []
    unit = next((s.removeprefix("--unit=") for s in flags if s.startswith("--unit=")), None)
    exact_launch = None
    if scope and invocation:
        exact_launch = bool(scope.get("systemd_scope_applied") is True and scope.get("probe_exit") == 0
                            and len(checker) >= 2 and checker[:2] == ["bash", "tools/check.sh"]
                            and invocation.get("argv") == checker and argv[-len(checker):] == checker
                            and flags[:3] == ["sudo", "-n", "systemd-run"] and "--scope" in flags
                            and "MemoryMax=6G" in flags and "MemorySwapMax=0" in flags)

    stages = {}
    for sample in samples:
        for phase in sample.get("phase", []):
            times = stages.setdefault(phase, [])
            if isinstance(sample.get("elapsed_seconds"), (float, int)):
                times.append(sample["elapsed_seconds"])
    observed = {name: {"first_s": min(times, default=None), "last_s": max(times, default=None)}
                for name, times in sorted(stages.items())}
    mem_events = counters(samples, "memory_events")
    pid_events = counters(samples, "pids_events")
    rc = invocation.get("exit_code")
    sig = next((s.name for s in signal.Signals if rc == -s.value), None)
    timed_out = invocation.get("timed_out")
    journal = end.get("messages") if end.get("journal_exit") == 0 and end.get("unit") == unit and unit else None
    journal_oom = any(re.search(r"\b(?:result ['\"]oom-kill['\"]|killed by the OOM killer\b)", m, re.I)
                      for m in journal or [])
    kill_counter = (mem_events or {}).get("oom_kill")
    oom_seen = True if journal_oom else (kill_counter["last"] > 0 if kill_counter else None)
    last = samples[-1] if samples else {}
    mem_limits = limits("memory_max")
    return {
        "github_run_id": result.get("github_run_id"),
        "official_verdict": verdict.get("verdict"), "verdict_reason": verdict.get("reason"),
        "exit_code": rc, "outer_signal": sig, "elapsed_seconds": invocation.get("elapsed_seconds"),
        "timed_out_by_driver": timed_out,
        "scope": {"unit": unit, "driver_flag": scope.get("systemd_scope_applied"),
                  "probe_exit": scope.get("probe_exit"), "actual_argv_6g_zero_swap": exact_launch,
                  "observed_memory_max": mem_limits, "observed_swap_max": None,
                  "both_limits_read_from_cgroup": None},
        "monitor": {"present": monitor.is_file(), "usable_samples": len(samples),
                    "process_phase_observations": observed or None, "last_sample_s": last.get("elapsed_seconds"),
                    "last_sample_phases": last.get("phase"),
                    "phase_marker_meaning": "prerequisite build = lake build; submitted Lean = lean --json, filename unrecorded; module staging = lean --run"},
        "high_water": {"memory_peak_bytes": maximum("memory_peak"),
                       "sampled_memory_current_max_bytes": maximum("memory_current"),
                       "sampled_pids_current_max": maximum("pids_current"), "pids_max_limits": limits("pids_max"),
                       "largest_process_rss_kib": maximum("largest_process_rss_kib"),
                       "largest_process_threads": maximum("largest_process_threads")},
        "events_first_to_last_sample": {"memory": mem_events, "pids": pid_events},
        "signal_evidence": {"scope_oom_kill_observed": oom_seen,
                            "scope_journal": journal,
                            "confirmed_termination_cause": "driver timeout killed the process group"
                            if timed_out is True and rc == 124 else None,
                            "outer_signal_attributable": False if sig else None,
                            "phase_at_termination": None},
        "read_errors": errors,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    if not args.receipt.is_dir():
        parser.error("receipt must be an extracted directory")
    print(json.dumps(summarize(args.receipt), indent=2))
