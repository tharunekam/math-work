#!/usr/bin/env python3
"""Create a self-contained exact-source packet, never submit it."""
import hashlib, json, pathlib, sys, zipfile
here = pathlib.Path(__file__).resolve().parent
repo = here.parent.parent
receipt = json.loads((here / "receipt.json").read_text(encoding="utf-8"))
dest = pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else here / "stock-verified-handoff.zip"
def sha256(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
payload = {}
for f in receipt["files"]:
    raw = (repo / f["source"]).read_bytes()
    assert sha256(raw) == f["sha256"], f["source"]
    assert blob(raw) == f["git_blob"], f["source"]
    assert f["exit"] == 0 and f["verdict"]["verdict"] == "accepted"
    assert "OMA guard: ok" in f["verdict"]["log"]
    payload[f["verdict"]["file"]] = raw
    payload["receipts/" + pathlib.Path(f["verdict"]["file"]).stem + ".json"] = (json.dumps(f, indent=2) + "\n").encode()
    print(f["verdict"]["file"], len(raw), sha256(raw))
payload["receipt.json"] = (here / "receipt.json").read_bytes()
payload["TITLE.txt"] = (receipt["publication_title"] + "\n").encode()
payload["BODY.md"] = (receipt["publication_body"] + "\n").encode()
payload["PUBLICATION_HOLD.md"] = ("# Stock verified, not filed\n\n" + "\n".join("- "+x for x in receipt["hold"]) + "\n").encode()
with zipfile.ZipFile(dest, "w", compression=zipfile.ZIP_DEFLATED) as z:
    for name, raw in payload.items():
        info = zipfile.ZipInfo(name, date_time=(1980,1,1,0,0,0))
        info.compress_type = zipfile.ZIP_DEFLATED
        z.writestr(info, raw)
with zipfile.ZipFile(dest) as z:
    assert z.testzip() is None
    assert set(z.namelist()) == set(payload)
    assert all(z.read(k) == v for k,v in payload.items())
print(dest, sha256(dest.read_bytes()))
