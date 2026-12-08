"""Inspect the immutable published Wu–Peng release without executing its code."""
import csv
import hashlib
import io
import json
import os
import pathlib
import urllib.request
import zipfile

DOI = "10.5281/zenodo.24616396"
ARCHIVE = "https://zenodo.org/records/24616396/files/PEIWEIWU-AYS/nonprimorial-jacobsthal-gaps-v1.0.0.zip?download=1"
EXPECTED_MD5 = "f9c7bf58781ce674cfaf410dc663a412"

def main():
    destination = pathlib.Path(os.environ.get("RUNNER_TEMP", ".")) / "wu-peng-24616396"
    destination.mkdir(exist_ok=True)
    request = urllib.request.Request(ARCHIVE, headers={"User-Agent": "math-work research verification"})
    with urllib.request.urlopen(request, timeout=60) as stream:
        data = stream.read(2_000_000)
    assert hashlib.md5(data, usedforsecurity=False).hexdigest() == EXPECTED_MD5
    print("SOURCE", DOI, "SHA256", hashlib.sha256(data).hexdigest())
    (destination / "release.zip").write_bytes(data)
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        for member in archive.infolist():
            if member.is_dir():
                continue
            print("RELEASE_FILE", member.filename, member.file_size)
            suffix = pathlib.PurePosixPath(member.filename).suffix.lower()
            if suffix not in {".csv", ".txt", ".json", ".tex", ".md"}:
                continue
            body = archive.read(member).decode("utf-8", errors="replace")
            if suffix == ".csv":
                rows = list(csv.reader(io.StringIO(body)))
                print("CSV_HEAD", json.dumps(rows[:3])[:2000])
            elif suffix == ".json":
                value = json.loads(body)
                print("JSON_HEAD", json.dumps(value, ensure_ascii=False)[:1800])
            else:
                for n, line in enumerate(body.splitlines(), start=1):
                    if any(term in line for term in ("H(44)", "H(45)", "44 &", "44 |", "44,", "44 \\", "44 &")):
                        print("RANK44_SOURCE", member.filename, n, line[:500])
if __name__ == "__main__":
    main()
