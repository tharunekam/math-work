"""Replay every closed packed bitmap identity in an isolated stock-kernel process."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--directory", required=True, type=Path)
    parser.add_argument("--receipt", required=True, type=Path)
    args = parser.parse_args()
    lean = args.lean.resolve()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise SystemExit("The supplied compiler does not match the official pin")

    checks = []
    files = ["basis.lean"] + [f"part{i}.lean" for i in range(16)]
    for filename in files:
        source = (args.directory / filename).resolve()
        command = [str(lean), str(source)]
        with tempfile.TemporaryDirectory(dir=args.receipt.parent, prefix="window-measure-") as directory:
            output_path = Path(directory) / "stdout.txt"
            error_path = Path(directory) / "stderr.txt"
            start = time.monotonic()
            timed_out = False
            with output_path.open("w") as output, error_path.open("w") as error:
                process = subprocess.Popen(command, stdout=output, stderr=error, start_new_session=True)
                try:
                    while True:
                        finished, status, usage = os.wait4(process.pid, os.WNOHANG)
                        if finished:
                            break
                        if time.monotonic() - start >= 300:
                            timed_out = True
                            os.killpg(process.pid, signal.SIGKILL)
                            _, status, usage = os.wait4(process.pid, 0)
                            break
                        time.sleep(0.1)
                    process.returncode = os.waitstatus_to_exitcode(status)
                finally:
                    if process.returncode is None:
                        os.killpg(process.pid, signal.SIGKILL)
                        _, status, usage = os.wait4(process.pid, 0)
                        process.returncode = os.waitstatus_to_exitcode(status)
            returncode = process.returncode
            stdout = output_path.read_text()
            stderr = error_path.read_text()
            elapsed = time.monotonic() - start
            peak = usage.ru_maxrss
        row = {
            "file": filename,
            "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "command": command,
            "returncode": returncode,
            "stdout": stdout,
            "stderr": stderr,
            "seconds": elapsed,
            "maximum_resident_kib": peak,
            "timeout_seconds": 300,
            "timed_out": timed_out,
        }
        row["accepted"] = returncode == 0 and stdout == "" and stderr == ""
        checks.append(row)
        data = {
            "lean": version,
            "registered_bound": 1000000,
            "window_width": 65536,
            "windows_required": 16,
            "full_theorem_checked": False,
            "all_closed_checks_passed": len(checks) == len(files) and all(check["accepted"] for check in checks),
            "checks": checks,
        }
        args.receipt.write_text(json.dumps(data, indent=2) + "\n")
        print(filename, returncode, round(elapsed, 2), peak, flush=True)
        if not row["accepted"]:
            print(stdout[:1000], stderr[:1000], flush=True)
            raise SystemExit("The closed kernel check did not pass")


if __name__ == "__main__":
    main()
