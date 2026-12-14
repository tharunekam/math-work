"""Small byte-preserving process and hashing helpers for the E128 support replay."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


def utc():
    return datetime.now(timezone.utc).isoformat()


def sha256_file(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def binding(path):
    data = Path(path).read_bytes()
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def write_json(path, obj):
    Path(path).write_bytes((json.dumps(obj, indent=2, sort_keys=True) + "\n").encode())


def require_binding(path, expected):
    actual = binding(path)
    for key in ("bytes", "sha256", "git_blob"):
        if actual[key] != expected[key]:
            raise ValueError(f"{path}: {key} mismatch")
    return actual


def relative(root, value):
    root = Path(root).resolve()
    p = Path(value)
    if p.is_absolute() or ".." in p.parts:
        raise ValueError(f"Not a repository-relative path: {value}")
    resolved = (root / p).resolve()
    if not resolved.is_relative_to(root) or not resolved.is_file():
        raise ValueError(f"Missing or escaping file: {value}")
    return resolved


def clean_environment(toolchain, lean_path=None, temporary=None):
    """No inherited Lean options, search paths, GitHub tokens, or compiler overrides."""
    env = {
        "PATH": str(Path(toolchain).resolve() / "bin") + os.pathsep + os.environ.get("PATH", ""),
        "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "PYTHONUTF8": "1",
        "LEAN_NUM_THREADS": "1", "MALLOC_ARENA_MAX": "2", "GIT_TERMINAL_PROMPT": "0",
    }
    if "HOME" in os.environ:
        env["HOME"] = os.environ["HOME"]
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path
    if temporary is not None:
        env["TMPDIR"] = str(Path(temporary).resolve())
    return env


class Recorder:
    """Every attempted process has separate original byte streams and an exit record."""
    def __init__(self, directory):
        self.root = Path(directory).resolve()
        self.root.mkdir(parents=True, exist_ok=True)
        if any(self.root.iterdir()):
            raise ValueError(f"Evidence directory must be empty: {self.root}")
        self.commands = []

    def run(self, label, command, *, cwd, env=None, timeout=1800, required=True):
        if not re.fullmatch(r"[A-Za-z0-9_.-]+", label):
            raise ValueError("Unsafe log label")
        stem = f"{len(self.commands):04d}-{label}"
        out = self.root / (stem + ".stdout")
        err = self.root / (stem + ".stderr")
        record = {
            "label": label, "command": [str(x) for x in command],
            "cwd": str(Path(cwd).resolve()), "started_at_utc": utc(),
            "timeout_seconds": timeout,
        }
        start = time.monotonic()
        proc = None
        error = None
        with out.open("wb") as stdout, err.open("wb") as stderr:
            try:
                proc = subprocess.Popen(record["command"], cwd=cwd, env=env,
                                        stdout=stdout, stderr=stderr, start_new_session=True)
                try:
                    proc.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    record["timed_out"] = True
                    os.killpg(proc.pid, signal.SIGTERM)
                    try:
                        proc.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
            except Exception as exc:
                error = f"{type(exc).__name__}: {exc}"
        record.update({
            "ended_at_utc": utc(), "seconds": round(time.monotonic() - start, 6),
            "exit_code": proc.returncode if proc is not None else None,
            "stdout": {"path": out.name, **binding(out)},
            "stderr": {"path": err.name, **binding(err)},
        })
        if error:
            record["launch_error"] = error
        self.commands.append(record)
        write_json(self.root / "commands.json", self.commands)
        print(f"{label}: exit={record['exit_code']} seconds={record['seconds']}", flush=True)
        if required and (record["exit_code"] != 0 or record.get("timed_out") or error):
            for name, path in (("stdout", out), ("stderr", err)):
                raw = path.read_bytes()
                if raw:
                    print(f"FAILED_COMMAND_DIAGNOSTICS {label} {name}", flush=True)
                    for line in raw[:100000].decode("utf-8", errors="replace").splitlines():
                        print("DIAGNOSTIC: " + line, flush=True)
            raise RuntimeError(f"{label} failed; see original byte streams")
        return record, out.read_bytes(), err.read_bytes()

    def index(self):
        paths = [p for p in self.root.rglob("*") if p.is_file() and p.name != "SHA256SUMS"]
        lines = [f"{sha256_file(p)}  {p.relative_to(self.root).as_posix()}" for p in sorted(paths)]
        (self.root / "SHA256SUMS").write_bytes(("\n".join(lines) + "\n").encode())
