"""Copy four pinned original artifacts after the independent W841 audit."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from pathlib import Path
import base64
import hashlib
import io
import json
import sys
import traceback
import urllib.request
import zipfile

INPUT = Path(sys.argv[1])
OUTPUT = Path(sys.argv[2])
OUTPUT.mkdir(parents=True, exist_ok=True)
CASES = json.loads(INPUT.read_bytes())
def retrieve(item):
    folder = OUTPUT / item["label"]
    folder.mkdir()
    report = {"input": item, "started_at": datetime.now(timezone.utc).isoformat(), "ok": False}
    try:
        request = urllib.request.Request(item["url"], headers={"User-Agent": "original-artifact-retention"})
        with urllib.request.urlopen(request, timeout=45) as response:
            data = response.read()
            report["http_status"] = response.status
        assert len(data) == item["bytes"], "archive size"
        assert hashlib.sha256(data).hexdigest() == item["sha256"], "external archive digest"
        (folder / "original.zip").write_bytes(data)
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            assert archive.testzip() is None, "archive CRC"
            reports = {}
            for name in archive.namelist():
                if name.endswith("/") or len(name) > 300:
                    continue
                leaf = name.rsplit("/", 1)[-1]
                if leaf in ("verdict.json", "verification.json", "square-verification.json", "checker.exit", "fresh.log"):
                    reports[name] = archive.read(name).decode("utf-8", errors="replace")
            report["members"] = archive.namelist()
        report.update(ok=True, sha256=hashlib.sha256(data).hexdigest(), bytes=len(data))
        return item, data, reports, report
    except Exception:
        report["error"] = traceback.format_exc()
        return item, None, {}, report
    finally:
        report["finished_at"] = datetime.now(timezone.utc).isoformat()
        (folder / "retrieval.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

failed = False
with ThreadPoolExecutor(max_workers=3) as pool:
    for future in as_completed([pool.submit(retrieve, item) for item in CASES]):
        item, data, reports, report = future.result()
        print("ORIGINAL RETRIEVAL " + json.dumps(report, sort_keys=True), flush=True)
        if data is None:
            failed = True
            continue
        print("BEGIN ORIGINAL ZIP BASE64 " + item["label"] + " " + item["sha256"], flush=True)
        print(base64.b64encode(data).decode("ascii"), flush=True)
        print("END ORIGINAL ZIP BASE64 " + item["label"], flush=True)
        for name, value in reports.items():
            print("BEGIN ORIGINAL DIAGNOSTIC " + item["label"] + " " + name, flush=True)
            print(value, end="", flush=True)
            print("\nEND ORIGINAL DIAGNOSTIC " + item["label"] + " " + name, flush=True)
raise SystemExit(1 if failed else 0)
