"""Record public signed priority and exact canonical blobs for verified or queued submissions."""
from datetime import datetime, timezone
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen
import hashlib
import json
import os
import time

FILES = [
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H1.lean",
    "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1.R1.lean",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1.R1.H1.lean",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1.R1.H2.lean",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1.R1.H3.lean",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H2.lean",
    "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H2.R1.lean",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H2.R1.H1.lean",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H2.R1.H2.lean"
]
REPO = "https://api.github.com/repos/lefttosolve2/open-math-agents"
OUT = Path("publication-receipt")
OUT.mkdir(exist_ok=True)


def fetch(url, name, *, github=False, missing=False):
    headers = {"User-Agent": "tharunekam/math-work-publication-check"}
    if github:
        headers.update({"Accept": "application/vnd.github+json",
                        "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"]})
    for attempt in range(3):
        try:
            with urlopen(Request(url, headers=headers), timeout=30) as response:
                data = response.read()
                (OUT / name).write_bytes(data)
                return json.loads(data)
        except HTTPError as exc:
            if missing and exc.code == 404:
                return None
            if exc.code not in (429, 500, 502, 503, 504) or attempt == 2:
                raise
        except URLError:
            if attempt == 2:
                raise
        time.sleep(2 ** attempt)
    raise RuntimeError(url)


def main():
    head = fetch(REPO + "/git/ref/heads/main", "upstream-head.json", github=True)["object"]["sha"]
    assert len(head) == 40
    queue = fetch("https://lefttosolve.com/api/queue?" + urlencode({
        "view": "earliest", "paths": ",".join(FILES)
    }), "signed-queue.json")
    if not isinstance(queue.get("earliest"), dict) or not queue.get("enabled") or not queue.get("live"):
        raise RuntimeError("Unexpected signed-queue response: " + repr(queue)[:400])
    files = {}
    for i, path in enumerate(FILES):
        raw = fetch(REPO + "/contents/" + quote(path) + "?ref=" + head,
                    "path-" + str(i) + ".json", github=True, missing=True)
        if raw is not None and (raw["type"] != "file" or raw["path"] != path or not raw["sha"]):
            raise ValueError("Unrecognized canonical file response for " + path)
        files[path] = {"canonical_blob": raw["sha"] if raw else None,
                       "earliest_signed": queue["earliest"].get(path)}
    report = {"read_at": datetime.now(timezone.utc).isoformat(), "canonical": head,
              "signed_queue_sha256": hashlib.sha256((OUT / "signed-queue.json").read_bytes()).hexdigest(),
              "signed_live": True, "paths": files}
    (OUT / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
