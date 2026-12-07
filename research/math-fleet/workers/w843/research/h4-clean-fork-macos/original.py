"""Recover the complete original accepted R2 clean-fork archive and cross-check its emitted receipt."""
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
from urllib.request import Request, urlopen
from zipfile import ZipFile

out = Path("result/original-r2")
out.mkdir(parents=True, exist_ok=True)
zip_path = out / "original.zip"
url = "https://nightly.link/tharunekam/math-work/actions/artifacts/16035545556.zip"
with urlopen(Request(url, headers={"User-Agent":"W843 original R2 clean-fork check"}), timeout=90) as response:
    archive = response.read()
assert len(archive) == 9261
assert hashlib.sha256(archive).hexdigest() == "8d27b7c3128bb64691e501d3170810504ae0bacfaf73e377fe6f4d23539eff4e"
zip_path.write_bytes(archive)
with ZipFile(zip_path) as zipped:
    assert zipped.testzip() is None
    entries = {}
    for member in zipped.infolist():
        if member.is_dir():
            continue
        path = PurePosixPath(member.filename)
        assert not path.is_absolute() and ".." not in path.parts and "\\" not in member.filename
        assert member.filename not in entries
        entries[member.filename] = zipped.read(member)
raw = entries["Reduction-verdict.json"]
assert hashlib.sha256(raw).hexdigest() == "d1b48eebc8098edb27b80ca73637d794ce3909501109878175ee48bdf57a2bd6"
verdict = json.loads(raw)
assert verdict["verdict"] == "accepted" and verdict["errors"] == []
assert "warning:" not in verdict["log"] and int(entries["Reduction.exit"]) == 0
clean = json.loads(entries["clean-tree.json"])
assert clean["commit"] == "c4d7657dd68756f54901d321e0d3096f5e29885e"
assert clean["files"]["Reduction"]["git_blob"] == "6ccecd1c61a7917f93f97794e4f4a866e74cff6b"
assert clean["files"]["Reduction"]["sha256"] == "7bc180ef7c9a51bdaa8c9cdb8df80011370f6d9c5b0dae8edbb66e15cc0e8490"
for name in ("Reduction-verdict.json","Reduction.exit","Reduction-command.txt","Reduction-checker.log",
             "lean-version.txt","clean-tree.json","platform.json"):
    (out / name).write_bytes(entries[name])
record = {"status":"ORIGINAL_ZIP_CRC_SHA_AND_LOG_DERIVED_RECEIPT_BYTE_MATCH",
          "run":47739769029,"job":146368041381,"artifact":16035545556,
          "sha256":hashlib.sha256(archive).hexdigest(),"members":len(entries),
          "receipt_sha256":hashlib.sha256(raw).hexdigest()}
(out / "verified.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
print("W843_CLEAN_R2_RECOVERED_ZIP_BASE64="+base64.b64encode(archive).decode("ascii"),flush=True)
print(json.dumps(record),flush=True)
