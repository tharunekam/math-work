"""Feed a running preorder certificate to the independently implemented replay."""
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

p = int(sys.argv[1])
if p not in (117, 118):
    raise ValueError("expected 117 or 118")
prefix = Path(__file__).parent
raw = prefix / f"p{p}.bin"
result = prefix / f"p{p}.result.json"
digest = hashlib.sha256()
count = 0
with subprocess.Popen([str(prefix.resolve() / "replay"), str(p), "/dev/stdin"],
                      stdin=subprocess.PIPE, stdout=subprocess.PIPE) as verifier:
    with raw.open("rb") as source:
        while True:
            block = source.read(65536)
            if block:
                digest.update(block)
                count += len(block)
                verifier.stdin.write(block)
                verifier.stdin.flush()
            elif result.stat().st_size:
                # A producer flushes and closes the trace before its final JSON.
                if source.tell() == raw.stat().st_size:
                    break
            else:
                if verifier.poll() is not None:
                    raise RuntimeError("proof stream rejected")
                time.sleep(0.2)
    verifier.stdin.close()
    receipt = verifier.stdout.read()
    if verifier.wait() != 0:
        raise RuntimeError("independent replay failed")
independent = json.loads(receipt)
producer = json.loads(result.read_bytes())
if not producer["unsat"] or any(independent[k] != producer[k]
                                for k in ("first_red", "splits", "conflict_leaves", "max_depth")):
    raise ValueError("producer and verifier disagree")
if count != independent["splits"] or independent["conflict_leaves"] != count + 1:
    raise ValueError("incomplete binary split tree")
print(json.dumps({"certificate_sha256": digest.hexdigest(), "bytes": count,
                  "source_independent_algorithm": independent, "exit": 0}, sort_keys=True))
