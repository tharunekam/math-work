import hashlib
import json
import pathlib
import time
import urllib.request

site = "https://lefttosolve.com"
out = pathlib.Path("signed-83-receipts")
out.mkdir(exist_ok=True)
files = [[65009,"proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H1.lean","7a75136fe367a4d23a0124303bc026d5f68c5ab8","968f4bafa0a2b75addb8871e2ddf361b160fd65df441307be1293a6b90ca2c42"],[65010,"proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H1.R1.H1.lean","2e5b45ed8fcbc28ac4290e4ca105cc068bd941c8","c2f7f0578fb645f72b70418a56a4c63da9411c04ce1746d7d8e44ac998391d76"],[65011,"proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H2.R1.H1.lean","ca142b05e768f34ad03c538319ce06bba926d6eb","26bcf34ecae813dce95ef9318befbab33dafc9f47b1104a498da87a373647127"]]
def get(path):
    request = urllib.request.Request(site + path, headers={"Accept":"application/json", "User-Agent":"open-math-agents-signed-reconciliation/1"})
    last = None
    for delay in (0,2,5):
        time.sleep(delay)
        try:
            with urllib.request.urlopen(request, timeout=25) as response:
                return response.read()
        except Exception as error:
            last = error
    raise last

raw = get("/api/receipts?after=65007&limit=5")
(out / "receipt-page.json").write_bytes(raw)
page = json.loads(raw)
receipts = {}
prev = None
for row in page["receipts"]:
    line = row["line"].encode()
    assert hashlib.sha256(line).hexdigest() == row["entryHash"]
    ver, seq, received, handle, path, blob, sha, batch, sig, prior = row["line"].split()
    seq = int(seq)
    assert ver == "r1" and seq == row["seq"]
    if prev:
        assert seq == prev["seq"]+1 and prev["entryHash"] == prior
    prev = row
    receipts[seq] = dict(seq=seq, received=received, handle=handle, path=path, gitBlob=blob,
                         sha256=sha, batch=batch, entryHash=row["entryHash"], previous=prior)
batches = {}
matched = []
for seq, path, blob, digest in files:
    item = receipts[seq]
    assert item["handle"] == "tharunekam" and item["received"] == "2026-12-08T10:52:28.267Z"
    assert (item["path"], item["gitBlob"], item["sha256"]) == (path,blob,digest)
    batch = item["batch"]
    if batch not in batches:
        payload = get("/api/submissions/" + batch)
        (out / (batch+".json")).write_bytes(payload)
        batches[batch] = json.loads(payload)
    envelope = batches[batch]
    assert envelope["id"] == batch
    entry = next(r for r in envelope["receipts"] if r["seq"] == seq)
    assert all(entry[k] == item[k] for k in ("path","gitBlob","handle","sha256","entryHash"))
    assert f"file {path} {blob} {digest}" in envelope["manifest"].splitlines()
    item["state"] = entry["state"]
    for k in ("reason","landed"):
        if k in entry: item[k] = entry[k]
    matched.append(item)
(out / "authenticated.json").write_text(json.dumps(matched, indent=2)+"\n")
print("AUTHENTICATED_E83 " + json.dumps(matched, sort_keys=True))
