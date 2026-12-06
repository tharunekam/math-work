"""Checkpoint newly produced square-search receipts on their owning branch."""
import base64
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, urlopen

mode, target, *command = sys.argv[1:]
modes = {"slots": ("siss22", r"assignment-first-\d+\.json"),
         "tails": ("siss", r"high-unknown-22-\d+\.json"),
         "prefixes": ("siss", r"raw-high-after-recovery-\d+\.json"),
         "order25": ("siss25", r"through52-(?:coordinates-\d+-0|source-\d+)\.json")}
folder, pattern = modes[mode]
root = Path(target).resolve()
root.mkdir(parents=True, exist_ok=True)
branch = "research/math-fleet/w101"
base = "research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/"
headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json",
           "User-Agent": "w101-geometric-archive", "X-GitHub-Api-Version": "2022-11-28"}
sent = {p.name for p in root.glob("*.json")}
def checkpoint():
    for p in sorted(root.glob("*.json")):
        if p.name in sent or not re.fullmatch(pattern, p.name):
            continue
        raw = p.read_bytes()
        json.loads(raw)
        route = "https://api.github.com/repos/tharunekam/math-work/contents/" + base + folder + "/" + p.name
        body = json.dumps({"message": "MO-314229: record " + mode + " search " + p.name + "; 0 sorry",
                           "branch": branch, "content": base64.b64encode(raw).decode()}).encode()
        for attempt in range(8):
            try:
                with urlopen(Request(route, data=body, method="PUT", headers=headers), timeout=45) as response:
                    stored = json.load(response)
                print("ARCHIVED", p.name, stored["commit"]["sha"], flush=True)
                break
            except HTTPError as exc:
                if exc.code not in (409, 422):
                    raise
                try:
                    with urlopen(Request(route + "?ref=" + quote(branch, safe=""), headers=headers), timeout=45) as response:
                        existing=json.load(response)
                    if base64.b64decode(existing["content"]) != raw:
                        raise RuntimeError("Conflicting existing proof receipt " + p.name)
                    break
                except HTTPError as check:
                    if check.code != 404:
                        raise
                if attempt == 7:
                    raise
                time.sleep(2 + attempt)
        sent.add(p.name)
proc=subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
for line in proc.stdout:
    print(line, end="", flush=True)
    checkpoint()
status=proc.wait()
checkpoint()
sys.exit(status)
