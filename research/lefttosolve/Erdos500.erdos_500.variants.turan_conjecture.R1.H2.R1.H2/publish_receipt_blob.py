"""Publish exact checker receipt bytes as an unreferenced math-work Git blob."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import urllib.request

BLOB_URL = "https://api.github.com/repos/tharunekam/math-work/git/blobs"


def publish(receipt: Path) -> str | None:
    try:
        content = receipt.read_bytes()
    except FileNotFoundError:
        print(f"Receipt absent at {receipt}")
        return None

    token = os.environ.get("GITHUB_TOKEN")
    output = os.environ.get("GITHUB_OUTPUT")
    if not token or not output:
        raise RuntimeError("GITHUB_TOKEN and GITHUB_OUTPUT are required for publication")

    header = f"blob {len(content)}\0".encode("ascii")
    expected_oid = hashlib.sha1(header + content).hexdigest()
    payload = json.dumps({
        "content": base64.b64encode(content).decode("ascii"),
        "encoding": "base64",
    }).encode("utf-8")
    request = urllib.request.Request(
        BLOB_URL,
        data=payload,
        method="POST",
        headers={
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
            "X-GitHub-Api-Version": "2022-11-28",
        },
    )
    with urllib.request.urlopen(request, timeout=60) as response:
        result = json.load(response)
    if not isinstance(result, dict) or result.get("sha") != expected_oid:
        raise RuntimeError("GitHub returned an unexpected receipt blob identity")

    with Path(output).open("a", encoding="utf-8", newline="\n") as stream:
        stream.write(f"blob_oid={expected_oid}\n")
    print(f"Published receipt blob {expected_oid} ({len(content)} bytes)")
    return expected_oid


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    arguments = parser.parse_args()
    publish(arguments.receipt)


if __name__ == "__main__":
    main()
