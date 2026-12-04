#!/usr/bin/env python3
"""Persistent development-only Lean checking over the installed LSP protocol.

Run with a fixed --document URI, then send one JSON object per stdin line:
  {"action": "check", "source": "/absolute/path/Example.lean"}
  {"action": "check", "text": "import Mathlib.Data.Nat.Basic\n...\n"}
  {"action": "close"}

The fixed document is an in-memory editor buffer. Source files are never edited.
Each change has a new version. Results require both version-matched fileProgress
completion and Lean's waitForILeans response for that version. This helper never
substitutes for a fresh direct Lean run or the unchanged official checker.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import queue
import signal
import subprocess
import sys
import threading
import time


MAX_FRAME = 64 * 1024 * 1024
MAX_SOURCE = 512 * 1024


def emit(value: dict) -> None:
    print(json.dumps(value, ensure_ascii=False), flush=True)


class LeanSession:
    def __init__(self, document: Path, extra_paths: list[Path], timeout: float):
        config = json.loads(Path(__file__).with_name("environment.json").read_text())
        self.document = document.resolve()
        self.uri = self.document.as_uri()
        self.timeout = timeout
        self.version = 0
        self.serial = 0
        self.opened = False
        self.done = False
        self.fatal = False
        self.diagnostics: list[dict] = []
        self.progress: list[dict] = []
        self.messages: queue.Queue = queue.Queue()
        self.write_lock = threading.Lock()
        self.stderr_path = self.document.with_suffix(".server.stderr.log")
        self.results_path = self.document.with_suffix(".server.results.jsonl")
        self.stderr = self.stderr_path.open("ab")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            [str(p.resolve()) for p in extra_paths] + [config["direct_lean_path"]]
        )
        env.pop("LEAN_SRC_PATH", None)
        lean = str(Path(config["lean_bin"]) / "lean")
        self.command = [lean, "--server", "-j1", "-DwarningAsError=true"]
        self.proc = subprocess.Popen(
            self.command,
            cwd=self.document.parent,
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=self.stderr,
            start_new_session=True,
        )
        threading.Thread(target=self._read_messages, daemon=True).start()
        request_id = self.request("initialize", {
            "processId": os.getpid(),
            "rootUri": self.document.parent.as_uri(),
            "workspaceFolders": [{
                "uri": self.document.parent.as_uri(),
                "name": self.document.parent.name,
            }],
            "capabilities": {
                "workspace": {"configuration": False},
                "textDocument": {
                    "publishDiagnostics": {
                        "relatedInformation": True,
                        "versionSupport": True,
                    },
                },
            },
            "clientInfo": {"name": "math-fleet-development", "version": "1"},
        })
        self._wait(request_id, timeout=120)
        self.notify("initialized", {})

    def _read_messages(self) -> None:
        try:
            while True:
                headers: dict[str, str] = {}
                while True:
                    line = self.proc.stdout.readline()
                    if not line:
                        raise EOFError("Lean server closed its output")
                    if line in (b"\r\n", b"\n"):
                        break
                    name, sep, value = line.decode("ascii").partition(":")
                    if not sep:
                        raise ValueError("Malformed LSP header")
                    headers[name.strip().lower()] = value.strip()
                length = int(headers["content-length"])
                if not 0 <= length <= MAX_FRAME:
                    raise ValueError("LSP frame exceeds the development client limit")
                body = self.proc.stdout.read(length)
                if len(body) != length:
                    raise EOFError("Truncated LSP frame")
                self.messages.put(json.loads(body))
        except Exception as error:
            self.messages.put(error)

    def send(self, message: dict) -> None:
        data = json.dumps({"jsonrpc": "2.0", **message}, ensure_ascii=False).encode()
        with self.write_lock:
            self.proc.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
            self.proc.stdin.flush()

    def request(self, method: str, params: dict) -> int:
        self.serial += 1
        self.send({"id": self.serial, "method": method, "params": params})
        return self.serial

    def notify(self, method: str, params: dict) -> None:
        self.send({"method": method, "params": params})

    def _consume(self, message: dict) -> None:
        method = message.get("method")
        params = message.get("params") or {}
        if "id" in message and method:
            if method == "workspace/configuration":
                result = [{} for _ in params.get("items", [])]
            elif method == "workspace/applyEdit":
                result = {"applied": False, "failureReason": "Development client does not edit files"}
            elif method in ("client/registerCapability", "client/unregisterCapability"):
                result = None
            else:
                self.send({"id": message["id"], "error": {
                    "code": -32601, "message": "Unsupported development client request",
                }})
                return
            self.send({"id": message["id"], "result": result})
        elif method == "textDocument/publishDiagnostics":
            if params.get("uri") == self.uri and params.get("version") == self.version:
                if params.get("isIncremental"):
                    self.diagnostics.extend(params.get("diagnostics", []))
                else:
                    self.diagnostics = params.get("diagnostics", [])
        elif method == "$/lean/fileProgress":
            doc = params.get("textDocument") or {}
            if doc.get("uri") == self.uri and doc.get("version") == self.version:
                self.progress = params.get("processing", [])
                self.fatal = any(p.get("kind") == 2 for p in self.progress)
                self.done = not self.progress

    def _wait(self, request_id: int, timeout: float | None = None) -> dict:
        start = time.monotonic()
        timeout = self.timeout if timeout is None else timeout
        next_heartbeat = start + 30
        while True:
            remaining = timeout - (time.monotonic() - start)
            if remaining <= 0:
                raise TimeoutError(f"Lean did not complete request {request_id} within {timeout}s")
            try:
                message = self.messages.get(timeout=min(5, remaining))
            except queue.Empty:
                if self.proc.poll() is not None:
                    raise RuntimeError(f"Lean server exited {self.proc.returncode}")
                if time.monotonic() >= next_heartbeat:
                    emit({"event": "processing", "version": self.version,
                          "elapsed_seconds": round(time.monotonic() - start, 1),
                          "pending_ranges": self.progress,
                          "diagnostics_so_far": len(self.diagnostics)})
                    next_heartbeat = time.monotonic() + 30
                continue
            if isinstance(message, Exception):
                raise message
            self._consume(message)
            if message.get("id") == request_id and "method" not in message:
                if "error" in message:
                    raise RuntimeError(json.dumps(message["error"]))
                return message

    def check(self, text: str, source: str | None = None) -> dict:
        raw = text.encode()
        if len(raw) > MAX_SOURCE:
            raise ValueError("Source exceeds the 512 KiB development limit")
        self.version += 1
        self.done = False
        self.fatal = False
        self.diagnostics = []
        self.progress = []
        start = time.monotonic()
        if not self.opened:
            self.notify("textDocument/didOpen", {"textDocument": {
                "uri": self.uri, "languageId": "lean4", "version": self.version, "text": text,
            }})
            self.opened = True
        else:
            self.notify("textDocument/didChange", {
                "textDocument": {"uri": self.uri, "version": self.version},
                "contentChanges": [{"text": text}],
            })
        barrier = self.request("$/lean/waitForILeans", {
            "uri": self.uri, "version": self.version,
        })
        self._wait(barrier)
        errors = [d for d in self.diagnostics if d.get("severity") == 1]
        warnings = [d for d in self.diagnostics if d.get("severity") == 2]
        complete = self.done and not self.fatal
        result = {
            "event": "checked", "development_only": True, "version": self.version,
            "complete": complete, "ok": complete and not errors and not warnings,
            "error_count": len(errors), "warning_count": len(warnings),
            "seconds": round(time.monotonic() - start, 3),
            "source": source, "source_sha256": hashlib.sha256(raw).hexdigest(),
            "diagnostics": self.diagnostics,
        }
        with self.results_path.open("a") as record:
            record.write(json.dumps(result, ensure_ascii=False) + "\n")
        return result

    def close(self) -> None:
        if self.proc.poll() is None:
            try:
                self._wait(self.request("shutdown", {}), timeout=5)
                self.notify("exit", {})
                self.proc.wait(timeout=5)
            except Exception:
                try:
                    os.killpg(self.proc.pid, signal.SIGTERM)
                    self.proc.wait(timeout=5)
                except ProcessLookupError:
                    pass
                except subprocess.TimeoutExpired:
                    os.killpg(self.proc.pid, signal.SIGKILL)
                    self.proc.wait()
        self.stderr.close()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--document", required=True, type=Path)
    parser.add_argument("--search-path", action="append", default=[], type=Path)
    parser.add_argument("--timeout", type=float, default=1800)
    args = parser.parse_args()
    if sys.stdin.isatty():
        import termios
        attrs = termios.tcgetattr(sys.stdin)
        attrs[3] &= ~termios.ECHO
        termios.tcsetattr(sys.stdin, termios.TCSANOW, attrs)
    session = LeanSession(args.document, args.search_path, args.timeout)
    emit({"event": "ready", "document": str(args.document), "development_only": True})
    try:
        for line in sys.stdin:
            try:
                command = json.loads(line)
                if command.get("action") == "close":
                    break
                if command.get("action") != "check":
                    raise ValueError("Expected action=check or action=close")
                source = command.get("source")
                text = Path(source).read_text() if source else command["text"]
                emit(session.check(text, source))
            except Exception as error:
                emit({"event": "error", "error": str(error), "development_only": True})
    finally:
        session.close()
    emit({"event": "closed"})
    return 0


if __name__ == "__main__":
    sys.exit(main())
