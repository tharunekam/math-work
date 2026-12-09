"""Preserve all previous native Sun receipts from the authenticated checkpoint."""
import hashlib
import io
import json
import os
from pathlib import Path
import urllib.error
import urllib.request
import zipfile

artifact_id = 16283083203
expected = "8e3cc56bffc967565eab4549ad1a9d7af37a97e7000469f73aafcb91a39c869a"
out = Path("results/previous-48299858886")
out.mkdir(parents=True, exist_ok=True)
headers = {"Authorization": "Bearer " + os.environ["ARTIFACT_READ_TOKEN"],
           "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
endpoint = "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/" + str(artifact_id)
with urllib.request.urlopen(urllib.request.Request(endpoint, headers=headers), timeout=60) as response:
    metadata_bytes = response.read()
metadata = json.loads(metadata_bytes)
assert metadata["workflow_run"]["id"] == 48299858886
assert metadata["digest"] == "sha256:" + expected
(out / "artifact.json").write_bytes(metadata_bytes)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, file, code, message, response_headers, new_url):
        return None
opener = urllib.request.build_opener(NoRedirect())
try:
    with opener.open(urllib.request.Request(endpoint + "/zip", headers=headers), timeout=60) as response:
        archive = response.read()
except urllib.error.HTTPError as response:
    if response.code not in (301, 302, 303, 307, 308):
        raise
    with urllib.request.urlopen(response.headers["Location"], timeout=120) as download:
        archive = download.read()
assert hashlib.sha256(archive).hexdigest() == expected
(out / "raw.zip").write_bytes(archive)
with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
    for name in bundle.namelist():
        relative = Path(name)
        assert not relative.is_absolute() and ".." not in relative.parts
        if name.endswith("/"):
            continue
        raw = bundle.read(name)
        destination = out / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        if relative.name in {"receipts.json", "summary.json", "native-identities.json", "compiled-manifest.json"}:
            print("SUN_PRIOR_CHECKPOINT " + name + " " + raw.hex(), flush=True)
