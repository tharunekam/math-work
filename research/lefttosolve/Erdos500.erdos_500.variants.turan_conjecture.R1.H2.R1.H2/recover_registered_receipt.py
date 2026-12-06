"""Recover an immutable registered-module receipt from its verified Actions archive."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "tharunekam/math-work"
ARTIFACT_ID = 15963980056
RUN_ID = 47583383946
SOURCE_COMMIT = "9a1e13c79d4c82254974428d3f56c621bd775559"
ARCHIVE_SHA256 = "7cd33b5e79bd23d0e0ac35b93e5f6533cd90b846a76055664c56f2de8de52a0e"
MAX_BYTES = 16 * 1024 * 1024


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def api_request(path, token):
    return urllib.request.Request(
        f"https://api.github.com/repos/{REPOSITORY}/{path}",
        headers={
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "w390-receipt-recovery",
        },
    )


def download_archive(token):
    with urllib.request.urlopen(api_request(f"actions/artifacts/{ARTIFACT_ID}", token),
                                timeout=60) as response:
        metadata = json.load(response)
    run = metadata.get("workflow_run", {})
    if (metadata.get("id") != ARTIFACT_ID or metadata.get("expired")
            or run.get("id") != RUN_ID or run.get("head_sha") != SOURCE_COMMIT
            or metadata.get("digest") != "sha256:" + ARCHIVE_SHA256):
        raise ValueError("Artifact identity or digest changed")
    request = api_request(f"actions/artifacts/{ARTIFACT_ID}/zip", token)
    opener = urllib.request.build_opener(NoRedirect)
    try:
        with opener.open(request, timeout=60) as response:
            archive = response.read(MAX_BYTES + 1)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise
        location = error.headers.get("Location", "")
        parsed = urllib.parse.urlparse(location)
        if parsed.scheme != "https" or not parsed.hostname or parsed.username or parsed.password:
            raise ValueError("Invalid artifact transfer location") from error
        # The signed transfer request carries no GitHub credentials.
        with urllib.request.urlopen(location, timeout=60) as response:
            archive = response.read(MAX_BYTES + 1)
    if len(archive) > MAX_BYTES:
        raise ValueError("Artifact exceeds recovery size limit")
    return archive


def read_receipt(archive, expected_digest, expected_commit, expected_modules):
    if hashlib.sha256(archive).hexdigest() != expected_digest:
        raise ValueError("Archive digest mismatch")
    with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
        matches = [info for info in bundle.infolist()
                   if PurePosixPath(info.filename).name == "helper-receipt.json"]
        if len(matches) != 1 or matches[0].file_size > MAX_BYTES:
            raise ValueError("Archive must contain exactly one bounded checker receipt")
        data = bundle.read(matches[0])
    report = json.loads(data.decode("utf-8"))
    files = report.get("files", {})
    if (report.get("commit") != expected_commit or report.get("scope") != "registered"
            or files.keys() != expected_modules.keys()):
        raise ValueError("Receipt revision, scope, or module set mismatch")
    for name, source_digest in expected_modules.items():
        record = files[name]
        if record.get("sha256") != source_digest or type(record.get("passed")) is not bool:
            raise ValueError(f"Invalid source binding or verdict for {name}")
    if type(report.get("passed")) is not bool or report["passed"] != all(
            record["passed"] for record in files.values()):
        raise ValueError("Receipt aggregate verdict mismatch")
    return data, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binding", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    binding = json.loads(args.binding.read_text(encoding="utf-8"))
    expected = {name + ".lean": digest for name, digest in binding["modules"].items()}
    if len(expected) != 32:
        raise ValueError("Expected the 32-module registered candidate")
    archive = download_archive(os.environ["GITHUB_TOKEN"])
    data, report = read_receipt(archive, ARCHIVE_SHA256, SOURCE_COMMIT, expected)
    args.destination.parent.mkdir(parents=True, exist_ok=True)
    args.destination.write_bytes(data)
    passed = sum(record["passed"] for record in report["files"].values())
    print(f"Recovered {passed}/{len(expected)} clean module records for {SOURCE_COMMIT}")
    for name, record in report["files"].items():
        if not record["passed"]:
            print(name)
            print(json.dumps(record, ensure_ascii=False, indent=2))
    print(f"Receipt SHA256 {hashlib.sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
