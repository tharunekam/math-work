"""Read the existing W141 and W129 signed publication records."""
import hashlib
import json
from pathlib import Path
import time
import urllib.request

RECORDS = (
    ("w141","https://lefttosolve.com/api/submissions/fe43ccb89e449221d4f9f600"),
    ("w129","https://lefttosolve.com/api/submissions/bc99e72730dad4652fd1141d"),
)

receipts = Path("replay/receipts")
receipts.mkdir(parents=True,exist_ok=True)
for worker, url in RECORDS:
    evidence = {"observed_at_utc":time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime()),
        "url":url}
    try:
        with urllib.request.urlopen(url,timeout=30) as response:
            raw = response.read()
            evidence["response_url"] = response.geturl()
        (receipts / (worker + "-registry-submission.json")).write_bytes(raw)
        evidence["sha256"] = hashlib.sha256(raw).hexdigest()
        if len(raw) <= 32768:
            print(worker.upper() + "_REGISTRY_PUBLIC " + raw.decode("utf-8"),flush=True)
    except Exception as error:
        evidence["error"] = str(error)
    (receipts / (worker + "-registry-observation.json")).write_bytes(
        (json.dumps(evidence,indent=2,sort_keys=True) + "\n").encode("utf-8"))
    print(worker.upper() + "_REGISTRY_OBSERVATION " + json.dumps(evidence,sort_keys=True),flush=True)
