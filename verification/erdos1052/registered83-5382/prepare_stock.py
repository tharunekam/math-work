"""Prepare one runner-local packet for the existing Windows stock-check driver."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

MANIFEST = "verification/erdos1052/registered83-5382/sources.json"
HELPERS = "verification/erdos1052/session-a091-terminals"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
BASE = "0aa280e36f1e529f6643d245454d6a81b5050795"
SESSION = "sess-20261208-0650-5382"


def git(*args):
    return subprocess.check_output(["git", "-C", "research", *args])


def committed(path):
    return git("show", "HEAD:" + path)


def main():
    head = git("rev-parse", "HEAD").decode().strip()
    assert head == os.environ["GITHUB_SHA"]
    packet = Path(os.environ["PACKET"])
    results = Path("results")
    (packet / "proofs").mkdir(parents=True)
    results.mkdir(exist_ok=True)
    raw = committed(MANIFEST)
    manifest = json.loads(raw)
    assert manifest["session"] == SESSION and manifest["upstream"] == BASE
    request = {"base": BASE, "formal": FORMAL, "session": SESSION, "proofs": {}}
    ancestors = set()
    for row in manifest["proofs"]:
        name = Path(row["target"]).name
        assert re.fullmatch(r"Erdos1052\.erdos_1052(?:\.R[0-9]+\.H[1-4])+\.lean", name)
        assert row["target"] == "proofs/" + name
        assert row["source"] == "lemmas/registered83-5382/" + name
        parts = name.removesuffix(".lean").split(".")
        assert row["parent"] == "reductions/" + ".".join(parts[:-1]) + ".lean"
        for end in range(3, len(parts), 2):
            ancestors.add("/reductions/" + ".".join(parts[:end]) + ".lean")
        data = committed(row["source"])
        assert hashlib.sha256(data).hexdigest() == row["sha256"]
        (packet / "proofs" / name).write_bytes(data)
        request["proofs"][name] = row["sha256"]
    assert len(request["proofs"]) == len(manifest["proofs"]) == 3
    driver = committed(HELPERS + "/check_batch.py")
    assert hashlib.sha256(driver).hexdigest() == "7d39510c56ce4be8e82d89dbb4107b0e45c3705f77154500517d33a9b93d0954"
    (packet / "check_batch.py").write_bytes(driver)
    encoded = (json.dumps(request, indent=2) + "\n").encode()
    (packet / "request.json").write_bytes(encoded)
    (results / "request.json").write_bytes(encoded)
    (results / "sources.json").write_bytes(raw)
    (results / "source-commit.txt").write_bytes((head + "\n").encode())
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
        print("sparse<<ANCESTORS", "/tools/", "/data/", *sorted(ancestors), "ANCESTORS", sep="\n", file=output)


if __name__ == "__main__":
    main()
