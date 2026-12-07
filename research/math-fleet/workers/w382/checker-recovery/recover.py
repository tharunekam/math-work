"""Recover exact original checker artifacts through their recorded SHA-256 pins."""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import io
import json
import os
import time
import urllib.error
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
OUTPUT = Path("original-checker-recovery")
OUTPUT.mkdir(exist_ok=True)
CONFIG = json.loads((ROOT / "request.json").read_bytes())
API = "https://api.github.com/repos/tharunekam/math-work"
HEADERS = {"Authorization": "Bearer " + os.environ["GH_TOKEN"],
           "Accept": "application/vnd.github+json",
           "X-GitHub-Api-Version": "2022-11-28"}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, file, code, message, headers, new_url):
        return None

def request(url, headers=None, redirect=True):
    opener = urllib.request.build_opener() if redirect else urllib.request.build_opener(NoRedirect)
    for attempt in range(3):
        try:
            return opener.open(urllib.request.Request(url, headers=headers or {}), timeout=60)
        except urllib.error.HTTPError as error:
            if error.code in (301, 302, 303, 307, 308) and not redirect:
                return error
            if error.code not in (502, 503, 504) or attempt == 2:
                raise
            time.sleep(2 * (attempt + 1))

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

summary = []
for item in CONFIG["artifacts"]:
    url = API + "/actions/artifacts/" + str(item["id"])
    with request(url, HEADERS) as response:
        metadata = json.load(response)
    assert metadata["id"] == item["id"]
    assert metadata["workflow_run"]["id"] == CONFIG["run"]
    assert metadata["workflow_run"]["head_sha"] == CONFIG["producer"]
    assert metadata["digest"] == "sha256:" + item["sha256"]
    with request(url + "/zip", HEADERS, redirect=False) as response:
        assert response.code in (302, 307)
        location = response.headers["Location"]
    with request(location) as response:
        original = response.read()
    assert len(original) == item["bytes"] and digest(original) == item["sha256"]
    archive_path = OUTPUT / (str(item["id"]) + ".zip")
    archive_path.write_bytes(original)
    git_blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
    print("W382_RECOVERED_ZIP " + json.dumps({
        "artifact": item["id"], "bytes": len(original), "sha256": digest(original),
        "git_blob": git_blob, "base64": base64.b64encode(original).decode()}), flush=True)
    members = []
    with zipfile.ZipFile(io.BytesIO(original)) as archive:
        assert archive.testzip() is None
        for name in archive.namelist():
            path = PurePosixPath(name)
            assert not path.is_absolute() and ".." not in path.parts
            raw = archive.read(name)
            assert len(raw) < 1024 * 1024
            text = raw.decode("utf-8")
            record = {"artifact": item["id"], "name": name,
                      "sha256": digest(raw), "bytes": len(raw), "content": text}
            print("W382_RECOVERED_FILE " + json.dumps(record, ensure_ascii=False), flush=True)
            target = OUTPUT / str(item["id"]) / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
            members.append({key: record[key] for key in ["name", "sha256", "bytes"]})
        verdict = json.loads(archive.read("verdict.json"))
        checker_exit = int(archive.read("checker.exit"))
        assert archive.read("producer.txt").decode().strip() == CONFIG["producer"]
        assert archive.read("canonical.txt").decode().strip() == CONFIG["canonical"]
    summary.append({"artifact": item["id"], "sha256": digest(original),
                    "candidate": item["candidate"], "file": verdict["file"],
                    "checker_exit": checker_exit, "verdict": verdict["verdict"],
                    "reason": verdict["reason"], "members": members})
(OUTPUT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print("W382_RECOVERY_SUMMARY " + json.dumps(summary), flush=True)
