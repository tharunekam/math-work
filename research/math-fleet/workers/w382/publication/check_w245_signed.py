"""Bind the five W245 clean-fork verdicts to their public signed receipts and current dispositions."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import sys
from urllib.request import Request, urlopen

here = Path(__file__).resolve().parent
worker = here.parent
helper = Path(sys.argv[1]).resolve()
output = Path(sys.argv[2]).resolve()
output.mkdir(parents=True, exist_ok=True)
assert sha256(helper.read_bytes()).hexdigest() == "317d6d8fdd4ede72a00836f89175056d5d537b9edb6a0188d1c656f1bd4ed46d"
spec = importlib.util.spec_from_file_location("signed_receipt", helper)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

def read(url, filename):
    request = Request(url, headers={"User-Agent":"W245 signed proof readback", "Accept":"application/json"})
    with urlopen(request, timeout=40) as response:
        assert response.status == 200
        raw = response.read()
    (output/filename).write_bytes(raw)
    return raw

filing = json.loads((here/"w245-signed-five.json").read_bytes())
fork = json.loads((worker/"audit/w245-clean-fork.json").read_bytes())
grades = json.loads((worker/"checker/w245-original-fork-verdicts.json").read_bytes())
proofs = {r["path"]:r for r in fork["files"]}
assert filing["clean_fork"] == fork["head"] == grades["fork"]
assert len(proofs) == 5 and set(proofs) == {r["path"] for r in grades["files"] if r["exit_status"] == 0 and r["verdict"]["verdict"] == "accepted"}
assert [r["sequence"] for r in filing["files"]] == [46809,46810,46811,46812,46814]
keys = read("https://github.com/tharunekam.keys", "registered-keys.txt")
packets, result = {}, []
for row in filing["files"]:
    seq = row["sequence"]
    raw = read(audit.SITE+"/r/"+str(seq), f"receipt-{seq}.json")
    receipt = json.loads(raw)
    assert receipt["seq"] == seq and receipt["receivedAt"] == row["received_at"]
    link = re.fullmatch(r"/api/submissions/([0-9a-f]{24})",receipt["submission"])
    assert link
    group = link[1]
    if group not in packets:
        packets[group] = read(audit.SITE+link[0], f"submission-{group}.json")
    original = proofs[row["path"]]
    proof = {"path":row["path"], "blob":original["sha"], "sha256":original["sha256"]}
    verdict = audit.verify(proof, raw, packets[group], keys)
    assert sha256(receipt["line"].encode()).hexdigest() == verdict["entry_hash"]
    state = next(r for r in json.loads(packets[group])["receipts"] if r["seq"] == seq)
    assert state["state"] == verdict["receipt_state"]
    result.append({"submission_id":group, "receipt":verdict, "current":state})
    print("W245_VERIFIED_SIGNED_FILE", json.dumps(result[-1]), flush=True)
assert len(result) == len(proofs)
(output/"verified.json").write_text(json.dumps(result,indent=2)+"\n")
