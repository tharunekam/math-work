#!/usr/bin/env python3
"""Isolated read-helper controls; no compiler, cgroup reads, or proof receipts."""
import argparse
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
from types import SimpleNamespace

sys.dont_write_bytecode = True


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    path = args.packet.resolve() / "run_hosted.py"
    spec = importlib.util.spec_from_file_location("memory_reader_control_driver", path)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    helper = next(n for n in ast.parse(path.read_text()).body
                  if isinstance(n, ast.FunctionDef) and n.name == "read_cgroup_memory_events")
    helper_text = ast.get_source_segment(path.read_text(), helper)
    cases = []
    for name, payload, error_at, expected in [
        ("raw_counts_preserved", b"low 0\nhigh 0\nmax 4\noom 1\noom_kill 1\n", None,
         "low 0\nhigh 0\nmax 4\noom 1\noom_kill 1\n"),
        ("unavailable_open", b"", "open", None),
        ("unavailable_read", b"", "read", None),
        ("oversized", b"x" * 4097, None, None),
        ("invalid_ascii", bytes([255]), None, None),
        ("empty", b"", None, None),
    ]:
        calls = []
        def open_stub(filename, flags):
            calls.append(("open", filename, flags))
            assert filename == "/sys/fs/cgroup/memory.events"
            assert flags == os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC
            if error_at == "open":
                raise PermissionError("isolated control: unavailable")
            return 71
        def read_stub(descriptor, count):
            calls.append(("read", descriptor, count))
            assert descriptor == 71 and count == 4097
            if error_at == "read":
                raise OSError("isolated control: unavailable")
            return payload
        def close_stub(descriptor):
            calls.append(("close", descriptor))
            assert descriptor == 71
        driver.os = SimpleNamespace(open=open_stub, read=read_stub, close=close_stub,
                                    O_RDONLY=os.O_RDONLY, O_NONBLOCK=os.O_NONBLOCK,
                                    O_CLOEXEC=os.O_CLOEXEC)
        observed = driver.read_cgroup_memory_events()
        assert observed == expected
        assert [c[0] for c in calls] == (["open"] if error_at == "open" else ["open", "read", "close"])
        cases.append({"case": name, "passed": True,
                      "result_is_null": observed is None,
                      "read_bound": 4097, "accepted_byte_cap": 4096,
                      "descriptor_closed_if_opened": True})
    report = {"kind": "isolated_cgroup_memory_reader_controls",
              "driver_sha256": sha(path.read_bytes()),
              "helper_source_sha256": sha(helper_text.encode()),
              "control_script_sha256": sha(Path(__file__).read_bytes()),
              "cases": cases, "actual_cgroup_reads": 0,
              "compiler_invocations": 0, "proof_receipts_created": 0,
              "acceptance_predicates_exercised_or_modified": False,
              "scope": "Only optional diagnostic read behavior; no kernel or process-success evidence."}
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
