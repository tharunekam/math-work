"""Reconcile the stock-accepted Erdős 142 parent and H4 with public filing and canonical bytes."""
from datetime import datetime, timezone
from hashlib import sha1, sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import sys
from urllib.error import HTTPError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

here = Path(__file__).resolve().parent
helper, dest = map(Path, sys.argv[1:3])
dest.mkdir(parents=True, exist_ok=True)
assert sha256(helper.read_bytes()).hexdigest() == "317d6d8fdd4ede72a00836f89175056d5d537b9edb6a0188d1c656f1bd4ed46d"
spec = spec_from_file_location("signed_receipt", helper)
audit = module_from_spec(spec)
spec.loader.exec_module(audit)
seen = {}
observations = []

def get(url, filename, allow_missing=False):
    request = Request(url, headers={"User-Agent": "Erdos142 public filing readback", "Accept": "*/*"})
    try:
        with urlopen(request, timeout=45) as response:
            assert response.status == 200
            raw = response.read()
            date = response.headers.get("Date")
    except HTTPError as exc:
        if exc.code != 404 or not allow_missing:
            raise
        observations.append({"url": url, "status": 404, "date": exc.headers.get("Date")})
        return None
    (dest / filename).write_bytes(raw)
    observations.append({"url": url, "status": 200, "date": date,
                         "filename": filename, "sha256": sha256(raw).hexdigest()})
    return raw

def mapping(obj, proofs):
    result = {}
    for key, state in obj["earliest"].items():
        matches = [p for p in proofs if p == key or Path(p).stem.casefold() == key.casefold()]
        assert len(matches) == 1 and isinstance(state, dict) and matches[0] not in result
        result[matches[0]] = state
    return result

proofs = {}
for dirname in ("four-capacities-accepted", "saturated-half-accepted"):
    release = json.loads((here / dirname / "release.json").read_bytes())
    path = release["upstream_path"]
    proof = {"path": path, "blob": release["source_git_blob"], "sha256": release["source_sha256"]}
    source = (here / dirname / path).read_bytes()
    assert sha256(source).hexdigest() == proof["sha256"]
    assert sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest() == proof["blob"]
    proofs[path] = proof
assert len(proofs) == 2
paths = ",".join(proofs)
site = audit.SITE
params = {"view": "earliest", "paths": paths}
queue = json.loads(get(site + "/api/queue?" + urlencode(params), "queue.json"))
assert queue["live"] is True
priorities = mapping(queue, proofs)
pending = mapping(json.loads(get(site + "/api/pending?" + urlencode({**params, "by": audit.SIGNER}),
                                 "pending.json")), proofs)
ref = json.loads(get("https://api.github.com/repos/lefttosolve2/open-math-agents/git/ref/heads/main",
                     "upstream-main.json"))["object"]["sha"]
assert re.fullmatch("[0-9a-f]{40}", ref)
result = []
for index, (path, proof) in enumerate(proofs.items()):
    row = {"proof": proof, "earliest_signed": priorities.get(path), "open_pr_priority": pending.get(path)}
    url = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/" + ref + "/" + quote(path)
    canonical = get(url, f"upstream-{index}.lean", allow_missing=True)
    row["canonical_sha256"] = None if canonical is None else sha256(canonical).hexdigest()
    row["canonical_bytes_match"] = row["canonical_sha256"] == proof["sha256"]
    priority = priorities.get(path)
    if priority is not None and priority["handle"] == audit.SIGNER:
        seq = priority["seq"]
        assert type(seq) is int and seq > 0
        signed = get(site + "/r/" + str(seq), f"receipt-{seq}.json")
        record = json.loads(signed)
        assert record["seq"] == seq and record["path"] == path
        link = re.fullmatch(r"/api/submissions/([0-9a-f]{24})", record["submission"])
        assert link
        group = link[1]
        if group not in seen:
            seen[group] = get(site + link[0], f"submission-{group}.json")
        packet = seen[group]
        entry, = [r for r in json.loads(packet)["receipts"] if r["seq"] == seq]
        if entry["sha256"] == proof["sha256"] and entry["gitBlob"] == proof["blob"]:
            if "keys" not in seen:
                seen["keys"] = get("https://github.com/" + audit.SIGNER + ".keys", "signer.keys")
            row["signed_verification"] = audit.verify(proof, signed, packet, seen["keys"])
            assert row["signed_verification"]["received_at"] == priority["receivedAt"]
            row["signed_disposition"] = entry
        else:
            row["different_bytes_already_filed"] = {"sha256": entry["sha256"], "blob": entry["gitBlob"]}
    result.append(row)
report = {"at": datetime.now(timezone.utc).isoformat(), "canonical": ref,
          "files": result, "observations": observations}
(dest / "readback.json").write_text(json.dumps(report, indent=2) + "\n")
print("ERDOS142_PAIR_READBACK", json.dumps(report, sort_keys=True), flush=True)
