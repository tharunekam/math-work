"""Read immutable original Green stock archives and verify each original checksum."""
import base64
import hashlib
import io
import json
import pathlib
import re
import subprocess
import sys
import zipfile

REPOSITORY = "tharunekam/math-work"
RUN = 47722837116
WORKER = "356e76327e560b2d286dc61fbe8e9fafa670cce7"
BASE = "7e6b05fc53cddc6821ff9ee689262533ae72e518"
PREFIX = "proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1."
LEAVES = {
    "H2": (146314220346, "5c3a50dde27f299b33d47486f472affe1c3ed9ed"),
    "H1": (146314220332, "a61d19d6e183b2cb7f3edfce18b7bf60e80e2e4b"),
    "H3": (146314220374, "3fad193facd5772089fb5b3c594311c0370a845c"),
    "H4": (146314220601, "6314d39c4b26f5d8978b5654046f06e3876430f0"),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def api(path):
    return subprocess.check_output(["gh", "api", f"repos/{REPOSITORY}/{path}"])


def verify_stock(data, metadata, leaf):
    require(len(data) == metadata["bytes"], "archive size")
    require(hashlib.sha256(data).hexdigest() == metadata["sha256"], "archive SHA-256")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        names = [item.filename for item in archive.infolist() if not item.is_dir()]
        require(len(names) == len(set(names)), "duplicate archive name")
        files = {name: archive.read(name) for name in names}
    digest_rows = files["SHA256SUMS"].decode().splitlines()
    matched = set()
    for row in digest_rows:
        match = re.fullmatch(r"([0-9a-f]{64})  \./(.+)", row)
        require(match is not None, "original checksum format")
        sha, name = match.groups()
        require(name not in matched and name in files, "member binding")
        require(hashlib.sha256(files[name]).hexdigest() == sha, "member checksum")
        matched.add(name)
    require(matched == set(files) - {"SHA256SUMS"}, "complete original member manifest")
    original_input = json.loads(files["input.json"])
    require(original_input["git_blob"] == LEAVES[leaf][1], "leaf source blob")
    require(original_input["worker_commit"] == WORKER, "independent worker commit")
    require(original_input["canonical_base"] == BASE, "canonical base")
    print("ORIGINAL_GREEN_STATUS", leaf, json.dumps({"members": sorted(files), "checker_exit": files.get("checker.exit", b"").decode("utf-8", "replace").strip(), "stderr": files.get("checker.stderr", b"").decode("utf-8", "replace")}, ensure_ascii=True, separators=(",", ":")))
    if "verdict.json" in files:
        verdict = json.loads(files["verdict.json"])
        require(verdict["file"] == PREFIX + leaf + ".lean", "original stock target")
        print("ORIGINAL_GREEN_STOCK", leaf, json.dumps(verdict, ensure_ascii=True, separators=(",", ":")))
    payload = base64.b64encode(data).decode("ascii")
    blocks = [payload[i:i + 3000] for i in range(0, len(payload), 3000)]
    for i, block in enumerate(blocks):
        print("ORIGINAL_GREEN_ARC", leaf, i, len(blocks), block)


def read_one(row):
    leaf = row["leaf"]
    job = json.loads(api(f"actions/jobs/{LEAVES[leaf][0]}"))
    require(job["run_id"] == RUN and job["run_attempt"] == 1, "original job")
    require(job["head_sha"] == WORKER and job["status"] == "completed", "completed original")
    require(job["name"] == f"Stock checker for {leaf}" and job["conclusion"] == row["conclusion"], "original job result")
    ident = row["artifact"]
    meta = json.loads(api(f"actions/artifacts/{ident}"))
    original = meta["workflow_run"]
    require(original["id"] == RUN and original["head_sha"] == WORKER, "artifact run")
    require(meta["name"] == f"w9061560-h2-partition-{leaf}-{WORKER}-1", "artifact case")
    require(meta["size_in_bytes"] == row["bytes"] and meta["digest"] == "sha256:" + row["sha256"], "artifact metadata")
    verify_stock(api(f"actions/artifacts/{ident}/zip"), row, leaf)


def main(path):
    records = json.loads(pathlib.Path(path).read_text())
    require(records and len(records) == len({r["leaf"] for r in records}), "unique records")
    errors = []
    for row in records:
        try:
            read_one(row)
        except Exception as error:
            errors.append(f"{row.get('leaf')}: {type(error).__name__}: {error}")
    if errors:
        raise RuntimeError("\n".join(errors))


if __name__ == "__main__":
    main(sys.argv[1])
