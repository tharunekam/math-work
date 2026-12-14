"""One-process, source-preserving Lean runner for session3beb exact residual rows."""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--label", required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--cwd", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=300)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.command and args.command[0] == "--":
        args.command = args.command[1:]
    if not args.command or not args.label.replace("-", "").replace("_", "").isalnum():
        raise SystemExit("invalid command or label")
    if not 0 < args.seconds <= 300:
        raise SystemExit("per-command budget must be within300seconds")
    root = Path(__file__).resolve().parents[5]
    workspace = root.parent
    runtime = workspace / "e1052-runtime"
    args.output_dir.mkdir(parents=True, exist_ok=True)
    record_path = args.output_dir / (args.label + ".json")
    paths = {kind: args.output_dir / (args.label + "." + kind) for kind in ("stdout", "stderr")}
    if record_path.exists() or any(path.exists() for path in paths.values()):
        raise SystemExit("refusing to overwrite command evidence")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, (runtime, root)))
    env["LEAN_NUM_THREADS"] = "1"
    sdk = workspace / "lean-runtime/elan/toolchains/leanprover--lean4---v4.33.1"
    env["PATH"] = str(sdk / "bin") + os.pathsep + env.get("PATH", "")
    record = {"session_id": "sess-20261214-0600-3beb", "argv": args.command,
              "cwd": str(args.cwd.resolve()), "lean_path": env["LEAN_PATH"],
              "timeout_seconds": args.seconds, "rss_limit_mib": 3500,
              "exit_code": None, "stopped_by": None, "max_sampled_rss_kib": 0}
    with (runtime / "lean-process.lock").open("a") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        record["started_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        start = time.monotonic()
        with paths["stdout"].open("wb") as stdout, paths["stderr"].open("wb") as stderr:
            process = subprocess.Popen(args.command, cwd=args.cwd, env=env,
                                       stdout=stdout, stderr=stderr, start_new_session=True)
            while process.poll() is None:
                try:
                    status = Path(f"/proc/{process.pid}/status").read_text()
                    rss = next((int(line.split()[1]) for line in status.splitlines()
                                if line.startswith("VmRSS:")), 0)
                except FileNotFoundError:
                    rss = 0
                record["max_sampled_rss_kib"] = max(record["max_sampled_rss_kib"], rss)
                if rss > 3500 * 1024:
                    record["stopped_by"] = "rss_limit"
                elif time.monotonic() - start > args.seconds:
                    record["stopped_by"] = "timeout"
                if record["stopped_by"]:
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
                    break
                time.sleep(0.05)
            record["exit_code"] = process.returncode
        record["seconds"] = round(time.monotonic() - start, 6)
        record["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    for name, path in paths.items():
        record[name] = {"path": str(path), "bytes": path.stat().st_size, "sha256": digest(path)}
    record_path.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record, indent=2), flush=True)
    raise SystemExit(0 if record["exit_code"] == 0 and record["stopped_by"] is None else 1)


if __name__ == "__main__":
    main()
