"""Recover and compare the original clean Windows ZIP with its already recorded raw stock verdicts."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
from urllib.request import HTTPRedirectHandler, Request, build_opener
from zipfile import ZipFile


class ArtifactRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        redirected = super().redirect_request(req, fp, code, msg, headers, newurl)
        if redirected is not None:
            redirected.remove_header("Authorization")
        return redirected


def main():
    expected_dir = Path(__file__).resolve().parent
    receipt = json.loads((expected_dir / "receipt.json").read_bytes())
    if receipt["run"] != 47782693474 or receipt["job"] != 146505242407:
        raise ValueError("wrong run")
    artifact = receipt["original_artifact"]
    if artifact["id"] != 16068060214 or artifact["size_in_bytes"] != 15222:
        raise ValueError("wrong original artifact")
    request = Request(artifact["archive_download_url"], headers={
        "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
        "Accept": "application/vnd.github+json",
        "User-Agent": "W843-original-checker-receipt",
    })
    with build_opener(ArtifactRedirect).open(request, timeout=60) as response:
        raw = response.read(15223)
    digest = hashlib.sha256(raw).hexdigest()
    if digest != artifact["digest"].removeprefix("sha256:") or len(raw) != 15222:
        raise ValueError("original ZIP did not match the GitHub digest")
    expected = {}
    for key in ("R2", "H1", "H2", "H3", "H4"):
        result = json.loads((expected_dir / (key + ".json")).read_bytes())
        expected[result["file"]] = result
    matched = {}
    with ZipFile(io.BytesIO(raw)) as archive:
        if archive.testzip() is not None:
            raise ValueError("ZIP CRC failed")
        names = archive.namelist()
        for name in names:
            if not name.endswith(".json"):
                continue
            obj = json.loads(archive.read(name))
            if isinstance(obj, dict) and obj.get("file") in expected and "verdict" in obj:
                if obj != expected[obj["file"]]:
                    raise ValueError("archived verdict changed: " + name)
                matched[obj["file"]] = name
    if set(matched) != set(expected):
        raise ValueError("missing original file verdicts: " + repr(sorted(set(expected) - set(matched))))
    print(json.dumps({"original_run": 47782693474, "sha256": digest, "bytes": len(raw),
                      "zip_entries": names, "accepted": matched}, sort_keys=True), flush=True)
    encoded = base64.b64encode(raw).decode("ascii")
    for i in range(0, len(encoded), 1500):
        print("W843_CLEAN_ZIP_47782693474", i, encoded[i:i + 1500], flush=True)


if __name__ == "__main__":
    main()
