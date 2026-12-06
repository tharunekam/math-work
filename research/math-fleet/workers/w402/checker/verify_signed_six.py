"""Verify the six W402 and one W141 public receipts against the approved source files and GitHub SSH keys."""
from datetime import datetime, timezone
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import sys
import urllib.error
import urllib.request

worker, helper, out = (Path(arg).resolve() for arg in sys.argv[1:])
out.mkdir(exist_ok=True, parents=True)
if sha256(helper.read_bytes()).hexdigest() != "317d6d8fdd4ede72a00836f89175056d5d537b9edb6a0188d1c656f1bd4ed46d":
    raise ValueError("the original W141 signature verifier changed")
spec = importlib.util.spec_from_file_location("signed_receipt", helper)
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)
intake = json.loads((worker/"publication/SIGNED-six.json").read_bytes())
rows = sorted(intake["by_path"].values(), key=lambda item: item["seq"])
if [row["seq"] for row in rows] != list(range(52016, 52022)):
    raise ValueError("expected the six provider-confirmed W402 sequences")
rows.append({"seq":43101,"path":"proofs/Erdos64.erdos_64.R4.H1.R1.H1.R1.H1.lean","blob":"2745b3db942582a735056c3becf01ca8dd119faf",
             "sha256":"7b250e8625be9c1c7944151220f7e6f6f32be26a4171fbccaa6f67ae10ac13a3",
             "receivedAt":"2026-12-05T15:26:56.897Z"})
def save(url, dest):
    req = urllib.request.Request(url, headers={"User-Agent":"bounded-graph-publication-audit","Accept":"application/json"})
    with urllib.request.urlopen(req, timeout=45) as res:
        if res.status != 200:
            raise ValueError("unsuccessful public response: "+url)
        data = res.read()
        observed = {"url":url, "http_date":res.headers.get("date"), "status":res.status,
                    "observed_at":datetime.now(timezone.utc).isoformat(), "sha256":sha256(data).hexdigest()}
    dest.write_bytes(data)
    (out/(dest.name+".meta.json")).write_text(json.dumps(observed,indent=2)+"\n")
    return data
keys = save("https://github.com/tharunekam.keys",out/"registered-keys.txt")
packets, results = {}, []
for row in rows:
    seq = row["seq"]
    raw = save(verifier.SITE + "/r/"+str(seq),out/("receipt-"+str(seq)+".json"))
    obj = json.loads(raw)
    if obj["seq"] != seq or obj["receivedAt"] != row["receivedAt"]:
        raise ValueError("receipt differs from the original source-service sequence/time")
    packet = re.fullmatch(r"/api/submissions/([0-9a-f]{24})",obj["submission"])
    if packet is None:
        raise ValueError("invalid public packet URL")
    if packet[1] not in packets:
        packets[packet[1]] = save(verifier.SITE+packet[0],out/("submission-"+packet[1]+".json"))
    result = verifier.verify(row,raw,packets[packet[1]],keys)
    result["submission_id"] = packet[1]
    results.append(result)
    (out/"verified.json").write_text(json.dumps(results,indent=2)+"\n")
    print("W402_ORIGINAL_SIGNED_FILE "+json.dumps(result),flush=True)
if len({r["submission_id"] for r in results[:6]}) != 1:
    raise ValueError("the observed W402 files came from different signed packets")
print("W402_SIGNED_CUSTODY_COMPLETE "+json.dumps({"files":len(results),"packets":list(packets)}),flush=True)
