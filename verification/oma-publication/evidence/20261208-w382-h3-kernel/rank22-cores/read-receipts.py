"""Save first-party signed receipt responses and their public filing states."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

SEQUENCES = (61614, 62866, 64044, 64361, 64414, 64505, 64506, 64507, 64508, 64509, 64510)
DEST = Path("signed-receipt-readback")


def main():
    DEST.mkdir(exist_ok=True)
    rows = []
    for seq in SEQUENCES:
        url = f"https://lefttosolve.com/r/{seq}"
        row = {"seq": seq, "url": url, "retrieved_at": datetime.now(timezone.utc).isoformat()}
        request = Request(url, headers={"Accept": "application/json", "User-Agent": "math-work receipt reconciliation"})
        try:
            try:
                response = urlopen(request, timeout=12)
            except HTTPError as error:
                response = error
            with response:
                raw = response.read()
                row.update(http=response.status, content_type=response.headers.get("Content-Type"),
                           body_sha256=hashlib.sha256(raw).hexdigest())
                (DEST / f"{seq}.body").write_bytes(raw)
            if row["http"] == 200:
                body = json.loads(raw)
                if body.get("seq") != seq or not body.get("entryHash") or not body.get("path"):
                    raise ValueError("response is missing the matching signed receipt")
                row.update({k: body.get(k) for k in ("state", "path", "entryHash", "receivedAt",
                                                       "handle", "landed", "reason", "submission")})
        except (OSError, URLError, ValueError, AttributeError) as error:
            row["error"] = str(error)
        rows.append(row)
        print(seq, row.get("http"), row.get("state"), row.get("landed"), row.get("error"), flush=True)
        (DEST / "readback.json").write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
