#!/usr/bin/env python3
"""Compute the remaining registered numerical certificates, preserving each exact result on W47."""
import base64
import json
import os
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w47"
RELATIVE = "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs"
URL = "https://api.github.com/repos/" + REPO + "/contents/" + RELATIVE + "/"

def api(name, method="GET", payload=None):
    data = None if payload is None else json.dumps(payload).encode()
    url = URL + urllib.parse.quote(name)
    if method == "GET":
        url += "?ref=" + urllib.parse.quote(BRANCH, safe="")
    request = urllib.request.Request(url, data=data, method=method, headers={
        "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
        "Accept": "application/vnd.github+json",
        "User-Agent": "math-work-W47-certificate-checker",
        "Content-Type": "application/json",
    })
    try:
        with urllib.request.urlopen(request, timeout=65) as response:
            return json.load(response)
    except urllib.error.HTTPError as error:
        if error.code == 404 and method == "GET":
            return None
        raise

def submit(name, command, note):
    if api(name) is not None:
        print("Existing", name, flush=True)
        return
    with tempfile.TemporaryDirectory() as temporary:
        out = Path(temporary) / "receipt.json"
        subprocess.run([str(out) if x == "@output" else x for x in command], cwd=ROOT, check=True)
        raw = out.read_bytes()
        json.loads(raw)
        for attempt in range(12):
            previous = api(name)
            if previous is not None:
                remote = base64.b64decode(previous["content"])
                if json.loads(remote) != json.loads(raw):
                    raise RuntimeError("Independent receipts differ for " + name)
                print("Independent match", name, flush=True)
                return
            try:
                result = api(name, "PUT", {"message": note + " (0 sorry)", "branch": BRANCH,
                    "content": base64.b64encode(raw).decode("ascii")})
                print(name, result["commit"]["sha"], flush=True)
                return
            except urllib.error.HTTPError as error:
                if error.code not in (409, 422, 500, 502, 503, 504):
                    raise
                time.sleep(min(30, 2 + 2 * attempt))
        raise RuntimeError("Could not publish " + name)

def main():
    if os.environ.get("GITHUB_REPOSITORY") != REPO:
        raise RuntimeError("Unexpected repository")
    mode, shard, total = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if not 0 <= shard < total:
        raise ValueError("Invalid shard")
    if mode == "gaps":
        for i in range(shard, 100, total):
            a, b = i * 2000, min(199150, (i + 1) * 2000)
            name = f"composite-2139-gap-{a:06d}-{b:06d}.json"
            submit(name, ["node", "generate-residual-certificate.js", "gap", "@output", str(a), str(b)],
                   f"A154258 verify composite-square gap range [{a},{b}) by two Lucas evaluations")
    elif mode == "fields":
        degrees = [34,36,40,42,45,50,56,60,20,22,24,25,26,27,30,35,44,48,49,52,54,55]
        for degree in degrees[shard::total]:
            name = f"1119-synchronized-degree-{degree}.json"
            submit(name, ["node","generate-residual-certificate.js","field","@output",str(degree)],
                   f"A154258 generate and independently check degree-{degree} synchronized order witnesses")
    elif mode == "aux":
        for i in range(shard, 10, total):
            lo, hi = max(2, i * 120000000 + 1), (i + 1) * 120000000
            name = f"1119-order-primes-{lo}-{hi}.json"
            submit(name, ["node","scan-synchronized-order-primes.js","--generate",str(lo),str(hi),"@output"],
                   f"A154258 verify auxiliary primes from {lo} through {hi} for synchronized orders")
    else:
        raise ValueError("Unknown certificate family")

if __name__ == "__main__":
    main()
