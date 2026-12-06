"""Collect attempt one of three pinned W877 Actions runs. All archived files are inert JSON strings."""

import base64
import hashlib
from io import BytesIO
import json
import os
import stat
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener
from zipfile import BadZipFile, ZipFile

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w877"
ROOT = "research/math-fleet/workers/w877/verification/actions"
RUNS = {
    47710444245: ("e2d68855cd6ac4649c5454c0b713c8dd8ac1f934", 1),
    47712148883: ("1c3dce04e42e42b5f23777c06cb49ef47541f184", 2),
    47714022907: ("ece38c2f02c2de6044310519f8ef00e24942103a", 3),
}
MAX_BYTES = 48 * 1024 * 1024
WINDOW = 40 * 60
R2_SHA = "71faddbaa6ac6190a420efbac0b76c1413de786de76e1b38b00228f951769cae"
W41 = """C4IndependentCounting C4EdgeBound C4AnchorCapacity C4AnchorGraph
C4PentagonSphereGeometry C4PentagonSphereCounting C4GirthSixOrder C4ExactSphereMatching
C4ExactSphereCounting C4NoFourFiveOrder C4PentagonDeletion C4PentagonPacking
CanonicalErdos159R2 C4DegreeNormalization C4StarPadding C4HighDegreeNormalization
C4RamseyLowerBound C4CanonicalDegreeBridge C4PentagonPackingPower""".split()


class SafeRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if urlsplit(newurl).scheme != "https" or req.get_method() != "GET":
            raise ValueError("unexpected API redirect")
        result = super().redirect_request(req, fp, code, msg, headers, newurl)
        if result and urlsplit(req.full_url).netloc != urlsplit(newurl).netloc:
            result.remove_header("Authorization")
        return result


def api(path, body=None, *, archive=False):
    req = Request("https://api.github.com/repos/" + REPO + "/" + path,
                  data=None if body is None else json.dumps(body).encode(),
                  method="GET" if body is None else "PUT", headers={
                      "Authorization": "Bearer " + os.environ["GH_TOKEN"],
                      "Accept": "application/vnd.github+json", "Content-Type": "application/json",
                      "User-Agent": "W877-receipt-collector", "X-GitHub-Api-Version": "2022-11-28"})
    with build_opener(SafeRedirect).open(req, timeout=60) as response:
        data = response.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError("API response exceeds collector size limit")
    return data if archive else json.loads(data)


def allowed_paths(version):
    if version == 1:
        return {"environment.txt", "compiler.log", "compiler-exit.txt", "axioms.txt"}
    names = {"environment.json", "summary.json"}
    workers = ["PentagonCorona", "PackingLemmas", "Erdos159DegreeRescale"]
    stages = ["lean-version", "fetch-R2", "build-R2"]
    if version == 3:
        workers += ["PackingCount", "DegreeTrim", "AnticompleteOrder", "AnticompletePower"]
        stages += ["build-formal-159", "W41RequiredAudits"] + ["w41-" + n for n in W41]
        names.update({"w41-revision.txt", "W41RequiredAudits/axioms.json"})
    for module in workers:
        names.update(module + "/" + f for f in ("source.sha256", "olean.sha256", "axioms.json"))
    if version == 3:
        for module in W41:
            names.update("w41-" + module + "/" + f for f in ("source.sha256", "olean.sha256"))
    for stage in workers + stages:
        names.update(stage + "/" + f for f in ("command.json", "stdout.log", "stderr.log", "exit.txt"))
    return names | {"fetch-R2/R_Erdos159_erdos_159_R2.lean", "fetch-R2/source.json", "build-R2/oleans.json"}


def read_receipt(data, version, sha):
    allowed = allowed_paths(version)
    files, excluded = {}, 0
    with ZipFile(BytesIO(data)) as z:
        members = z.infolist()
        if len(members) > 500 or sum(m.file_size for m in members) > MAX_BYTES:
            raise ValueError("receipt ZIP exceeds collector limits")
        for m in members:
            if m.is_dir():
                continue
            mode = m.external_attr >> 16
            if m.filename not in allowed or stat.S_IFMT(mode) not in (0, stat.S_IFREG) or mode & 0o111:
                excluded += 1
                continue
            if m.filename in files:
                raise ValueError("duplicate expected artifact member")
            raw = z.read(m)
            if m.filename.endswith(".lean") and hashlib.sha256(raw).hexdigest() != R2_SHA:
                raise ValueError("embedded registered reduction differs from its pin")
            files[m.filename] = raw.decode("utf-8")
    if "environment.txt" in files and "worker=" + sha not in files["environment.txt"].splitlines():
        raise ValueError("compiler receipt worker identity mismatch")
    if "environment.json" in files and json.loads(files["environment.json"]).get("worker") != sha:
        raise ValueError("compiler receipt worker identity mismatch")
    return files, excluded


def publish(run_id, filename, record):
    """Contents API create-only; a racing branch update is retried without overwriting a file."""
    path = f"contents/{ROOT}/run-{run_id}/attempt-1/{filename}.json"
    data = (json.dumps(record, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()
    if len(data) > 90 * 1024 * 1024:
        raise ValueError("receipt record exceeds GitHub file limit")
    oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    for retry in range(5):
        try:
            existing = api(path + "?ref=" + BRANCH)
        except HTTPError as e:
            if e.code != 404:
                raise
        else:
            if existing.get("sha") != oid:
                raise ValueError("existing evidence differs; refusing replacement")
            return
        if retry == 4:
            raise ValueError("create-only evidence write still unresolved after retries")
        try:
            result = api(path, {"branch": BRANCH, "message": f"W877: archive run {run_id} {filename}",
                                "content": base64.b64encode(data).decode()})
            if result["content"]["sha"] != oid:
                raise ValueError("created blob did not match evidence")
            return
        except HTTPError as e:
            if e.code not in (409, 422, 500, 502, 503, 504):
                raise
        except (URLError, TimeoutError):
            pass
        time.sleep(2 ** retry)


def source_run(run_id):
    sha, _ = RUNS[run_id]
    info = api(f"actions/runs/{run_id}/attempts/1")
    if (info["id"], info["run_attempt"], info["head_sha"], info["head_branch"], info["event"],
        info["path"], info["repository"]["full_name"], info["head_repository"]["full_name"]) != (
        run_id, 1, sha, BRANCH, "push", ".github/workflows/w877-check.yml", REPO, REPO):
        raise ValueError("pinned source run identity mismatch")
    return info


def collect(run_id, final):
    sha, version = RUNS[run_id]
    info = source_run(run_id)
    record = {"repository": REPO, "branch": BRANCH, "worker_commit": sha, "run_id": run_id,
              "attempt": 1, "run_url": f"https://github.com/{REPO}/actions/runs/{run_id}",
              "run_status": info["status"], "run_conclusion": info.get("conclusion"), "root_proved": False}
    if info["status"] != "completed":
        if not final:
            return False
        status = info["status"]
        if status not in {"queued", "requested", "waiting", "in_progress", "pending"}:
            raise ValueError("unrecognized incomplete run status")
        print(f"Outstanding at cutoff: {record['run_url']} ({status}); no receipt committed", flush=True)
        return True

    name = ("w877-pentagon-corona" if version == 1 else "w877-erdos159") + f"-{run_id}-1"
    listing = api(f"actions/runs/{run_id}/artifacts?per_page=100")
    if listing["total_count"] > len(listing["artifacts"]):
        raise ValueError("artifact list unexpectedly requires pagination")
    matches = [a for a in listing["artifacts"] if a["name"] == name]
    if not matches or (len(matches) == 1 and matches[0]["expired"]):
        if not final and not matches:
            return False
        record["collection"] = "expected artifact expired" if matches else "expected artifact missing"
        record["expected_artifact"] = name
        publish(run_id, "expired" if matches else "missing", record)
        return True
    if len(matches) != 1:
        raise ValueError("duplicate expected artifacts")
    artifact = matches[0]
    metadata = artifact.get("workflow_run")
    if metadata and (metadata["id"] != run_id or metadata["head_sha"] != sha):
        raise ValueError("artifact origin mismatch")
    aid = int(artifact["id"])
    blob = api(f"actions/artifacts/{aid}/zip", archive=True)
    digest = "sha256:" + hashlib.sha256(blob).hexdigest()
    if artifact.get("digest") and artifact["digest"] != digest:
        raise ValueError("GitHub archive digest mismatch")
    files, excluded = read_receipt(blob, version, sha)
    workers = ["PentagonCorona", "PackingLemmas", "Erdos159DegreeRescale"]
    if version == 3:
        workers += ["PackingCount", "DegreeTrim", "AnticompleteOrder", "AnticompletePower"]
    expected = {"compiler.log", "compiler-exit.txt"} if version == 1 else {
        f"{module}/{entry}" for module in workers
        for entry in ("command.json", "stdout.log", "stderr.log", "exit.txt")}
    missing = sorted(expected - files.keys())
    record.update(artifact_name=name, artifact_id=aid, archive_digest=digest, artifact_present=True,
                  artifact_url=f"https://github.com/{REPO}/actions/runs/{run_id}/artifacts/{aid}",
                  collection="all artifact text captured" if files and not excluded else "partial artifact",
                  compiler_records_complete=not missing, missing_compiler_evidence=missing,
                  excluded_members=excluded, files=files)
    publish(run_id, "receipt", record)
    return True


def main():
    pending, deadline = set(RUNS), time.monotonic() + WINDOW
    failed = []
    while pending:
        final = time.monotonic() >= deadline
        for run_id in sorted(pending):
            try:
                if collect(run_id, final):
                    pending.remove(run_id)
            except (HTTPError, URLError, TimeoutError, OSError, ValueError, KeyError, BadZipFile) as e:
                # Never log redirect URLs or bearer credentials.
                reason = f"HTTP {e.code}" if isinstance(e, HTTPError) else (
                    str(e) if type(e) is ValueError else type(e).__name__)
                print(f"Run {run_id}: {reason}", flush=True)
                if final:
                    failed.append(run_id)
                    pending.remove(run_id)
                    try:
                        info = source_run(run_id)
                        if info["status"] == "completed":
                            publish(run_id, "collection-error", {
                                "run_id": run_id, "attempt": 1, "worker_commit": RUNS[run_id][0],
                                "run_url": f"https://github.com/{REPO}/actions/runs/{run_id}",
                                "run_conclusion": info.get("conclusion"),
                                "collection": "error", "reason": reason, "root_proved": False})
                    except (OSError, ValueError, KeyError):
                        print(f"Run {run_id}: could not persist error record", flush=True)
        if pending:
            time.sleep(min(120, max(0, deadline - time.monotonic())))
    if failed:
        raise SystemExit("Collection errors for " + ", ".join(map(str, failed)))


if __name__ == "__main__":
    main()
