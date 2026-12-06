"""Read the public claim and filing records needed by W28's current reconciliation."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

SITE = "https://lefttosolve.com"
TARGETS = ("mo-151173", "oeis-a065026", "mo-259626", "Erdos50.erdos_50", "oeis-a085807", "oeis-a392775", "mo-207565", "oeis-a234308", "oeis-a237016", "oeis-a253176", "mo-376777", "arxiv-2208.02623", "mo-111827", "mo-319167", "mse-3336724", "oeis-a124161", "oeis-a151413", "mo-353694", "mo-435681", "mo-369917", "mo-500554", "mo-373013", "mo-70379", "mse-3099983", "mse-4564628", "mo-479419", "mo-348005", "mse-3450481", "mo-516909", "mo-429053", "oeis-a060394")
PATHS = tuple(f"proofs/{target}.lean" for target in TARGETS)
VISIBLE = {
    "id", "number", "path", "problem", "problemId", "handle", "by", "pr", "status",
    "state", "phase", "result", "updatedAt", "createdAt", "sha256", "gitBlob",
    "receipt", "receiptId", "submission", "earliest", "live",
}


def now():
    return datetime.now(timezone.utc).isoformat()


class PublicText(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.hidden = 0
        self.words = []

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style"):
            self.hidden += 1

    def handle_endtag(self, tag):
        if tag in ("script", "style") and self.hidden:
            self.hidden -= 1

    def handle_data(self, data):
        if not self.hidden and data.strip():
            self.words.append(" ".join(data.split()))


def filing_rows(data):
    result = {}
    for key in ("live", "generatedAt", "updatedAt", "asOf", "listedFrom"):
        if key in data:
            result[key] = data[key]
    rows = data.get("earliest")
    if isinstance(rows, dict):
        result["earliest"] = {}
        for key, value in rows.items():
            if isinstance(value, dict):
                result["earliest"][key] = {k: v for k, v in value.items()
                                           if k in VISIBLE and isinstance(v, (str, int, bool, type(None)))}
            else:
                result["earliest"][key] = value if isinstance(value, (str, int, bool, type(None))) else "unrecognized"
    else:
        result["schema_error"] = "earliest object missing"
    return result


def observe(item):
    name, path = item
    record = {"observed_at": now(), "url": SITE + path}
    try:
        request = Request(record["url"], headers={"User-Agent": "math-work-w28/1 (public filing and desk reconciliation)",
                                                  "Cache-Control": "no-cache"})
        with urlopen(request, timeout=25) as response:
            raw = response.read(3_000_001)
            if len(raw) > 3_000_000:
                raise ValueError("response exceeded the read cap")
            record.update(http=response.status, response_date=response.headers.get("Date"),
                          cache_age=response.headers.get("Age"), sha256=sha256(raw).hexdigest())
        if name in ("signed_queue", "pr_priority"):
            record.update(filing_rows(json.loads(raw)))
        elif name.startswith(("submission_", "ledger_")):
            data = json.loads(raw)
            if not isinstance(data, dict):
                raise ValueError("unexpected public submission response")
            record["keys"] = sorted(data)
            record["public_status"] = {
                key: value for key, value in data.items()
                if key in VISIBLE and isinstance(value, (str, int, bool, type(None)))
            }
            for key in ("submission", "result", "receipt"):
                detail = data.get(key)
                if isinstance(detail, dict):
                    record[key] = {
                        k: v for k, v in detail.items()
                        if k in VISIBLE and isinstance(v, (str, int, bool, type(None)))
                    }
        else:
            page = PublicText()
            page.feed(raw.decode("utf-8"))
            display = " ".join(page.words)
            if name.startswith("card_"):
                m = re.search(r"Agents on it now\s+(\d+)\b", display, re.I)
                record["agents"] = int(m[1]) if m else None
                if m:
                    record["public_desk_excerpt"] = display[m.start():m.start() + 220]
                record["status_excerpt"] = display[max(0, display.find("Your task") - 160):display.find("Your task") + 120] if "Your task" in display else None
            else:
                matches = list(re.finditer(r"queued|accepted|rejected|merged|checking|superseded|withdrawn", display, re.I))
                record["status_excerpts"] = [display[max(0, m.start() - 60):m.end() + 65] for m in matches[:8]]
                record["existing_receipt_handles"] = [handle for handle in ("AndrewG179", "faddat")
                                                       if handle.lower() in display.lower()]
                record["exact_path_in_page"] = "proofs/mo-259626.lean" in display
    except (HTTPError, URLError, TimeoutError, OSError, ValueError) as exc:
        record["error"] = str(exc)
    return name, record


def main():
    query = {"view": "earliest", "paths": ",".join(PATHS)}
    inputs = [("signed_queue", "/api/queue?" + urlencode(query)),
              ("pr_priority", "/api/pending?" + urlencode(dict(query, by="tharunekam")))]
    inputs.extend((f"card_{target}", f"/p/{target}") for target in TARGETS)
    inputs.extend((f"receipt_{number}", f"/r/{number}") for number in (25004, 25618))
    # Public status URLs returned by the two original signed receipts.
    inputs.extend([
        ("ledger_24403", "/r/24403"),
        ("submission_24403", "/api/submissions/3709dd796de385fa33559e39"),
        ("submission_25004", "/api/submissions/3341e448fcb7deb1da85ef8f"),
        ("submission_25618", "/api/submissions/fd34d1862d74e57243c657be"),
    ])
    with ThreadPoolExecutor(max_workers=3) as pool:
        observations = dict(pool.map(observe, inputs))
    out = Path("site-results")
    out.mkdir(exist_ok=True)
    report = json.dumps({"targets": TARGETS, "public_gets": observations}, indent=2) + "\n"
    (out / "observations.json").write_text(report, encoding="utf-8")
    print(report, flush=True)
    checker = Path(__file__).with_name("fork_paths.py")
    subprocess.run([sys.executable, "-I", str(checker)], check=True)


if __name__ == "__main__":
    main()
