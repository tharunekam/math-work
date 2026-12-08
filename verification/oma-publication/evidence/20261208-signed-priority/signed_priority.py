"""Read the project's public priority views for a pinned list of canonical file paths."""

import datetime as dt
import hashlib
import io
import json
import os
from pathlib import Path
import sys
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from zipfile import ZipFile

UTC = dt.timezone.utc
REPO = "tharunekam/math-work"
BASE = "https://lefttosolve.com/api/"
VIEWS = {
    "signed": ("queue", None),
    "except_publisher": ("pending", "tharunekam"),
    "except_upstream": ("pending", "lefttosolve2"),
}
SAVED_RUN = 47916271809
SAVED_HEAD = "bed3b0b9a4fa1d1a6e4dfc3758538f5c2b79bce9"
ARTIFACT = "exact-filing-order-and-publisher-regression"
SAVED_MAC_JOB = 147044728025
SAVED_MAC_RUN = 47938298444
SAVED_MAC_HEAD = "109a6fc99f8b4810c1f515e8643162249fc4b4f6"
MAC_LABELS = {
    "signed": "signed",
    "earlier PRs except submitting account": "except_publisher",
    "earlier PRs except upstream account": "except_upstream",
}


def now():
    return dt.datetime.now(UTC).isoformat()


def timestamp(value):
    parsed = dt.datetime.fromisoformat(value.replace("Z", "+00:00"))
    if parsed.tzinfo is None:
        raise ValueError("unqualified timestamp")
    return parsed


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")


def public_url(view, paths):
    route, author = VIEWS[view]
    args = {"view": "earliest", "paths": ",".join(paths)}
    if author:
        args["by"] = author
    return BASE + route + "?" + urlencode(args)


def valid(view, body, paths):
    rows = body["earliest"]
    if not isinstance(rows, dict):
        raise ValueError("missing priority mapping")
    allowed = set(paths)
    if view != "signed":
        allowed.update(Path(path).stem.lower() for path in paths)
    if any(key not in paths and key.lower() not in allowed for key in rows):
        raise ValueError("unexpected path set")
    if view == "signed":
        if body.get("live") is not True:
            raise ValueError("live signed queue unavailable")
    else:
        timestamp(body["asOf"])
    for row in rows.values():
        identity = row["handle" if view == "signed" else "by"]
        number = row["seq" if view == "signed" else "pr"]
        if not isinstance(identity, str) or not identity or int(number) < 1:
            raise ValueError("incomplete priority record")
        if view == "signed":
            timestamp(row["receivedAt"])
        elif identity.casefold() == VIEWS[view][1].casefold():
            raise ValueError("excluded author returned")


def fetch(url, limit, token=None):
    headers = {"Accept": "application/json", "User-Agent": "math-work-public-priority"}
    request = Request(url, headers=headers)
    if token:
        request.add_unredirected_header("Authorization", "Bearer " + token)
    with urlopen(request, timeout=20) as response:
        raw = response.read(limit + 1)
        if len(raw) > limit:
            raise ValueError("response exceeds expected size")
        return response.status, raw


def github(route, token, binary=False):
    url = "https://api.github.com/repos/" + REPO + "/actions/" + route
    _, raw = fetch(url, 4 * 1024 * 1024, token)
    return raw if binary else json.loads(raw)


def fresh(at):
    age = (dt.datetime.now(UTC) - timestamp(at)).total_seconds()
    return 0 <= age <= 300


def old_linux(token):
    run = github(f"runs/{SAVED_RUN}", token)
    if run["head_sha"] != SAVED_HEAD or run["status"] != "completed" or not fresh(run["updated_at"]):
        return
    rows = github(f"runs/{SAVED_RUN}/artifacts", token)["artifacts"]
    for artifact in rows:
        if artifact["name"] != ARTIFACT or artifact["expired"]:
            continue
        data = github(f"artifacts/{artifact['id']}/zip", token, True)
        with ZipFile(io.BytesIO(data)) as z:
            report = json.loads(z.read("filing-order.json"))
            for view, item in report["responses"].items():
                raw = z.read(view + ".json")
                if item["http"] == 200 and fresh(item["at"]) and json.loads(raw) == item["body"]:
                    yield view, report["paths"], item["at"], item["body"], raw, f"run {SAVED_RUN} artifact {artifact['id']}"


def old_mac(token, original):
    run = github(f"runs/{SAVED_MAC_RUN}", token)
    if run["head_sha"] != SAVED_MAC_HEAD or run["status"] != "completed" or not fresh(run["updated_at"]):
        return
    logs = github(f"jobs/{SAVED_MAC_JOB}/logs", token, True).decode("utf-8-sig")
    for line in logs.splitlines():
        _, sep, data = line.partition(" {")
        if not sep:
            continue
        try:
            entry = json.loads("{" + data)
        except ValueError:
            continue
        if not isinstance(entry, dict):
            continue
        view = MAC_LABELS.get(entry.get("read"))
        if not view or entry.get("http") != 200 or entry.get("error") or not fresh(entry["utc"]):
            continue
        if entry["url"] == public_url(view, original) and len(entry.get("sha256", "")) == 64:
            yield view, original, entry["utc"], entry["body"], None, f"job {SAVED_MAC_JOB} raw SHA-256 {entry['sha256']}"


def main(manifest, destination):
    values = json.loads(Path(manifest).read_text(encoding="utf-8"))
    paths = values["paths"]
    if not paths or len(paths) > 22 or len(set(paths)) != len(paths):
        raise ValueError("expected 1 to 22 distinct registered paths")
    out = Path(destination)
    out.mkdir(parents=True, exist_ok=True)
    report = {"started": now(), "paths": paths, "responses": [], "reuse_reads": []}
    covered = {view: set() for view in VIEWS}
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token:
        for name, source in [("linux", old_linux(token)), ("mac", old_mac(token, paths[:15]))]:
            try:
                for view, prior, at, body, raw, origin in source:
                    valid(view, body, prior)
                    overlap = set(paths).intersection(prior) - covered[view]
                    if not overlap:
                        continue
                    covered[view].update(overlap)
                    row = {"view": view, "paths": prior, "at": at, "http": 200, "body": body,
                           "url": public_url(view, prior), "reused": origin}
                    if raw is not None:
                        (out / f"{view}-{name}.json").write_bytes(raw)
                        row["raw_sha256"] = digest(raw)
                    report["responses"].append(row)
            except Exception as exc:
                report["reuse_reads"].append({"source": name, "error": str(exc)})
    for view in VIEWS:
        missing = [p for p in paths if p not in covered[view]]
        if not missing:
            continue
        url = public_url(view, missing)
        row = {"view": view, "paths": missing, "url": url, "at": now(), "http": None}
        try:
            status, raw = fetch(url, 1024 * 1024)
            (out / f"{view}-fresh.json").write_bytes(raw)
            row.update(http=status, raw_sha256=digest(raw), body=json.loads(raw))
            valid(view, row["body"], missing)
            covered[view].update(missing)
        except HTTPError as exc:
            raw = exc.read(1024 * 1024)
            (out / f"{view}-http-error.bin").write_bytes(raw)
            row.update(http=exc.code, error=str(exc), raw_sha256=digest(raw))
        except Exception as exc:
            row["error"] = str(exc)
        report["responses"].append(row)
    report["missing"] = {v: sorted(set(paths) - done) for v, done in covered.items()}
    report["completed"] = now()
    save(out / "priority.json", report)
    print("OMA_EXACT_PRIORITY " + json.dumps(report, ensure_ascii=True), flush=True)
    return int(any(report["missing"].values()))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: signed_priority.py targets.json OUTPUT_DIRECTORY")
    raise SystemExit(main(sys.argv[1], sys.argv[2]))
