#!/usr/bin/env python3
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("names", nargs="*", help="Optional exact entrypoint names from manifest.json")
    options = parser.parse_args()
    base = Path(__file__).resolve().parent
    manifest = json.loads((base / "manifest.json").read_bytes())
    sources = base / "sources"
    cwd = sources / "research-notes/asymptotic"
    for name, expected in manifest["sourceGitBlobs"].items():
        data = (sources / name).read_bytes()
        header = b"blob " + str(len(data)).encode("ascii") + b"\0"
        if hashlib.sha1(header + data).hexdigest() != expected:
            raise RuntimeError("source hash " + name)
    valid = {p["name"] for p in manifest["programs"]}
    if set(options.names) - valid:
        parser.error("unknown entrypoint " + str(sorted(set(options.names) - valid)))
    for p in manifest["programs"]:
        if options.names and p["name"] not in options.names:
            continue
        expected = (base / p["stdout"]).read_bytes()
        if hashlib.sha256(expected).hexdigest() != p["stdoutSha256"]:
            raise RuntimeError("receipt hash " + p["name"])
        got = subprocess.run(["node", p["name"], *p["args"]], cwd=cwd, capture_output=True)
        if got.returncode:
            sys.stderr.buffer.write(got.stderr)
            raise RuntimeError("entrypoint failed: " + p["name"])
        if got.stdout != expected:
            raise RuntimeError("stdout differs: " + p["name"])
        print("pass", p["name"], p["stdoutSha256"], flush=True)

if __name__ == "__main__":
    main()
