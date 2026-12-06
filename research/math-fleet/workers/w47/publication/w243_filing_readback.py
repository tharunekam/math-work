"""Read the official W243 filing, W241/W22 prerequisites and signed controls."""
import datetime
import hashlib
import json
import pathlib
import re
import subprocess
import tempfile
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

W245 = ["reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.H1.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.H2.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.H3.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.H4.lean"]
WATCH.extend(W245)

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

def exact_envelope(seq):
    window = public("receipts", {"after": seq - 2, "limit": 3})
    assert window.get("http") == 200, window
    rows = window["body"]["receipts"]
    assert [r["seq"] for r in rows] == [seq - 1, seq, seq + 1]
    for i, r in enumerate(rows):
        assert hashlib.sha256(r["line"].encode()).hexdigest() == r["entryHash"]
        if i:
            assert r["line"].split()[-1] == rows[i - 1]["entryHash"]
    row = rows[1]
    fields = row["line"].split()
    assert len(fields) == 10 and fields[:7] == ["r1", str(seq), "2026-12-05T23:32:39.230Z", "tharunekam", TARGET, "83dfec4461cba4cf0695d64d175070532eafb3f4", SOURCE_SHA256]
    sid = fields[7]
    assert re.fullmatch("[0-9a-f]{24}", sid)
    envelope = public("submissions/" + sid, {})
    assert envelope.get("http") == 200, envelope
    body = envelope["body"]
    assert body["id"] == sid and body["handle"] == "tharunekam"
    matching = [r for r in body["receipts"] if r["seq"] == seq]
    assert len(matching) == 1
    actual = matching[0]
    for key, expected in {"path": TARGET, "gitBlob": fields[5], "sha256": SOURCE_SHA256, "entryHash": row["entryHash"]}.items():
        assert actual[key] == expected
    manifest = body["manifest"].encode()
    assert all(k.encode() in manifest for k in [TARGET, fields[5], SOURCE_SHA256])
    signature = body["signature"].encode()
    request = urllib.request.Request("https://github.com/tharunekam.keys", headers={"User-Agent": "math-work-W243-signature"})
    with urllib.request.urlopen(request, timeout=30) as response:
        authorized = response.read().decode().splitlines()
    with tempfile.TemporaryDirectory() as tmp:
        here = pathlib.Path(tmp)
        (here / "signature").write_bytes(signature)
        (here / "allowed_signers").write_text("".join("tharunekam " + k + "\n" for k in authorized if k), encoding="utf8")
        verification = subprocess.run(["ssh-keygen","-Y","verify","-f",str(here / "allowed_signers"),"-I","tharunekam","-n","lefttosolve-submit","-s",str(here / "signature")],input=manifest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=False)
    assert verification.returncode == 0, verification.stdout.decode()
    return {"sequence":seq,"submission":sid,"row":actual,"ledger_window":window["body"],"submission_record":body,"ssh_verification":verification.stdout.decode().strip()}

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
    report["w245_group"] = {path: {"signed":queue.get("earliest",{}).get(path),"pending":pending.get("earliest",{}).get(path)} for path in W245}
    if exact is not None:
        assert exact["seq"] == 45971
        report["verified_envelope"] = exact_envelope(exact["seq"])
    pathlib.Path("w243-filing-readback.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, separators=(",", ":")))
    if not verified:
        raise SystemExit("Official filing endpoints could not be reconciled")

if __name__ == "__main__":
    main()
