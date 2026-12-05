"""Read the official W243 filing, W241/W22 prerequisites and signed controls."""
import datetime
import hashlib
import json
import pathlib
import urllib.error
import urllib.parse
import urllib.request

TARGET = "proofs/Erdos64.erdos_64.R2.H2.R1.H2.R1.H1.lean"
SOURCE_SHA256 = "9703afa27c41629355ca9aa44e9d2cdf5825e4271a3772daaa80741396799891"
CONTROL = "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.lean"
W241 = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1"
W22 = "Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1"
WATCH = [TARGET, CONTROL] + [
    "proofs/" + stem + ".lean" for stem in
    ("Erdos64.erdos_64", "Erdos64.erdos_64.R2.H2", "Erdos64.erdos_64.R2.H2.R1.H2")
] + ["proofs/" + stem + ".H" + str(i) + ".lean" for stem in [W241, W22] for i in [3, 4]]

def public(endpoint, query):
    url = "https://lefttosolve.com/api/" + endpoint + "?" + urllib.parse.urlencode(query)
    req = urllib.request.Request(url, headers={"User-Agent": "tharunekam-math-work-filing-readback/1.0", "Accept": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=35) as response:
            data = response.read()
            return {"url": url, "http": response.status, "response_sha256": hashlib.sha256(data).hexdigest(),
                    "body": json.loads(data)}
    except (OSError, ValueError) as exc:
        return {"url": url, "error": str(exc)}

def main():
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    queries = {"queue": {"view": "earliest", "paths": ",".join(WATCH)},
               "pending": {"view": "earliest", "by": "tharunekam", "paths": ",".join(WATCH)}}
    seen = {key: public(key, query) for key, query in queries.items()}
    queue = seen["queue"].get("body", {})
    pending = seen["pending"].get("body", {})
    verified = (queue.get("enabled") is True and queue.get("live") is True
                and isinstance(queue.get("earliest"), dict) and isinstance(pending.get("earliest"), dict))
    exact = queue.get("earliest", {}).get(TARGET)
    report = {"queried_at": now, "expected_w243_sha256": SOURCE_SHA256, "w243_path": TARGET,
              "w243_exact_signed": exact, "w243_account_pending": pending.get("earliest", {}).get(TARGET),
              "positive_control": {"path": CONTROL, "expected_sequence": 43098,
                                   "response": queue.get("earliest", {}).get(CONTROL)},
              "endpoints_valid": verified, "responses": seen}
    pathlib.Path("w243-filing-readback.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, separators=(",", ":")))
    if not verified:
        raise SystemExit("Official filing endpoints could not be reconciled")

if __name__ == "__main__":
    main()
