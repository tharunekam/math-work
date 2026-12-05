from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from urllib.error import HTTPError
import json

p1191 = "Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1"
p1052 = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3"
target = "proofs/" + p1191 + ".H1.lean"
paths = [target, "reductions/" + p1191 + ".lean", "reductions/" + p1052 + ".lean",
         "proofs/" + p1052 + ".H1.lean"]
controls = dict(zip(paths[1:], [43103, 43296, 43295]))
out = Path("scope-receipts")
out.mkdir(exist_ok=True)

def read(query):
    key, url = query
    req = Request(url, headers={"User-Agent": "mathematical-priority-audit/1.0",
                                "Cache-Control": "no-cache"})
    try:
        with urlopen(req, timeout=40) as response:
            raw = response.read()
            payload = json.loads(raw)
            record = {"url": url, "status": response.status, "body": payload,
                      "sha256": sha256(raw).hexdigest()}
    except (HTTPError, OSError, ValueError) as error:
        record = {"url": url, "error": str(error)}
    (out / (key + ".json")).write_text(json.dumps(record, indent=2) + "\n")
    return key, record

def main():
    query = {"view": "earliest", "paths": ",".join(paths)}
    questions = []
    for host in ("lefttosolve.com", "www.lefttosolve.com"):
        for endpoint in ("queue", "pending"):
            questions.append((host + "-" + endpoint,
                              "https://" + host + "/api/" + endpoint + "?" + urlencode(query if endpoint == "queue" else dict(query, by="tharunekam"))))
    with ThreadPoolExecutor(4) as pool:
        answers = dict(pool.map(read, questions))
    for key, record in answers.items():
        data = record.get("body", {})
        print(key, datetime.now(timezone.utc).isoformat(), record.get("status"),
              json.dumps(data)[:15000], record.get("error"), flush=True)
    for host in ("lefttosolve.com", "www.lefttosolve.com"):
        data = answers[host + "-queue"].get("body", {})
        assert data.get("live") and data.get("enabled"), data
        earliest = data["earliest"]
        for path, seq in controls.items():
            assert earliest[path]["seq"] == seq and earliest[path]["handle"] == "tharunekam"
        assert answers[host + "-pending"].get("status") == 200
    print("Newly checked exact priority path", target, flush=True)

if __name__ == "__main__":
    main()
