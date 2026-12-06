"""Select exact midpoint checks after retiring superseded queued runs."""

import hashlib
import json
import os
import pathlib
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone


class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        if urllib.parse.urlsplit(new_url).scheme != "https":
            raise RuntimeError("An HTTPS redirect is required")
        redirected = super().redirect_request(request, response, code, message, headers, new_url)
        if redirected is not None:
            old_host = urllib.parse.urlsplit(request.full_url).hostname
            new_host = urllib.parse.urlsplit(new_url).hostname
            if old_host != new_host:
                redirected.remove_header("Authorization")
        return redirected


package_path = pathlib.Path(sys.argv[1])
source = package_path.parent
package = json.loads(package_path.read_text())
results = pathlib.Path("results")
results.mkdir(exist_ok=True)
manifest_bytes = (source / "registered-proof-tree.json").read_bytes()
assert hashlib.sha256(manifest_bytes).hexdigest() == package["registered_manifest_sha256"]
manifest = json.loads(manifest_bytes)
assert package["source_commit"] == manifest["registered_source_commit"]
expected = {entry["path"]: entry for entry in manifest["files"]}
assert len(expected) == 22
assert {p.name for p in source.glob("arxiv-2609.07551.*.lean")} == {
    pathlib.Path(path).name for path in expected
}
for path, entry in expected.items():
    data = (source / pathlib.Path(path).name).read_bytes()
    assert len(data) == entry["utf8_bytes"] <= manifest["byte_limit"], path
    assert hashlib.sha256(data).hexdigest() == entry["sha256"], path
    header = b"blob " + str(len(data)).encode() + b"\0"
    assert hashlib.sha1(header + data).hexdigest() == entry["git_blob"], path
for entry in package["targets"] + package["prerequisites"]:
    assert expected[entry["path"]] == entry
targets = [entry["path"] for entry in package["targets"]]
assert targets and len(set(targets)) == len(targets)
assert os.environ["GITHUB_REPOSITORY"] == package["repository"] == "tharunekam/math-work"
headers = {
    "Authorization": "Bearer " + os.environ["GH_TOKEN"],
    "Accept": "application/vnd.github+json",
}
opener = urllib.request.build_opener(SafeRedirect())


def read_bytes(url):
    request = urllib.request.Request(url, headers=headers)
    with opener.open(request, timeout=30) as response:
        return response.read()


def read_json(url):
    return json.loads(read_bytes(url))


def same_closure(path, specification):
    previous_hashes = specification.get("previous_sha256", package["previous_sha256"])
    previous_statement = specification.get(
        "previous_statement_sha256", package["previous_statement_sha256"]
    )
    if previous_statement != manifest["catalog_sha256"]:
        return False
    while path in expected:
        if previous_hashes.get(path) != expected[path]["sha256"]:
            return False
        path = expected[path]["parent"]
    return path == manifest["catalog"]


def read_run(specification):
    url = (
        f'https://api.github.com/repos/{package["repository"]}/actions/runs/'
        f'{specification["run_id"]}'
    )
    run = read_json(url)
    assert run["head_sha"] == specification["head_sha"]
    assert run["head_branch"] == package["branch"]
    assert run["path"] == specification["workflow"]
    assert set(specification["targets"]) <= set(targets)
    return url, run


def accepted_targets(url, specification, record):
    response = read_json(url + "/jobs?filter=latest&per_page=100")
    jobs = response["jobs"]
    assert response["total_count"] == len(jobs)
    accepted = set()
    record["job_logs"] = []
    for job in jobs:
        if job["status"] != "completed" or job["conclusion"] in ("cancelled", "skipped"):
            continue
        log_url = (
            f'https://api.github.com/repos/{package["repository"]}/actions/jobs/'
            f'{job["id"]}/logs'
        )
        raw = read_bytes(log_url)
        name = f'prior-run-{specification["run_id"]}-job-{job["id"]}.log'
        (results / name).write_bytes(raw)
        record["job_logs"].append({
            "job_id": job["id"], "file": name,
            "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
        })
        for line in raw.decode("utf-8", errors="replace").splitlines():
            start = line.find('{"file":')
            if start < 0:
                continue
            try:
                verdict = json.loads(line[start:])
            except ValueError:
                continue
            path = verdict.get("file")
            if path not in specification["targets"]:
                continue
            if not same_closure(path, specification):
                continue
            if (
                verdict.get("ok") is True
                and verdict.get("verdict") == "accepted"
                and verdict.get("reason")
                == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
            ):
                accepted.add(path)
    return accepted


def permit_pool_replacement(specification):
    url, run = read_run(specification)

    def get_job():
        response = read_json(url + "/jobs?filter=latest&per_page=100")
        assert response["total_count"] == 1 and len(response["jobs"]) == 1
        job = response["jobs"][0]
        assert job["id"] == specification["job_id"] and job["run_id"] == specification["run_id"]
        return job

    assert run["id"] == specification["run_id"] and run["run_attempt"] == 1
    assert run["repository"]["full_name"] == package["repository"]
    assert all(same_closure(path, specification) for path in specification["targets"])
    job = get_job()
    record = {
        "run": run["id"], "job": job["id"], "head": run["head_sha"],
        "initial_status": run["status"], "initial_conclusion": run["conclusion"],
        "cancel_requested": False, "proceed": False,
    }
    if run["status"] == "completed" and run["conclusion"] == "cancelled":
        record["proceed"] = True
    elif run["status"] == "queued" and job["status"] == "queued" and not job.get("runner_name"):
        _, run = read_run(specification)
        job = get_job()
        if run["status"] == "queued" and job["status"] == "queued" and not job.get("runner_name"):
            try:
                request = urllib.request.Request(url + "/cancel", data=b"", headers=headers, method="POST")
                with opener.open(request, timeout=30) as response:
                    assert response.status == 202
                record["cancel_requested"] = True
            except urllib.error.HTTPError as error:
                if error.code != 409:
                    raise
            for _ in range(30):
                _, run = read_run(specification)
                if run["status"] == "completed":
                    record["proceed"] = run["conclusion"] == "cancelled"
                    break
                if not record["cancel_requested"]:
                    break
                time.sleep(1)
    record["final_status"] = run["status"]
    record["final_conclusion"] = run["conclusion"]
    (results / "pool-guard.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record), flush=True)
    return record["proceed"]


current_pool = package.get("pool_predecessor")
if current_pool is not None and not permit_pool_replacement(current_pool):
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
        output.write("replay=false\n")
    sys.exit(0)


snapshots = []
for specification in package["superseded_runs"]:
    url, run = read_run(specification)
    snapshots.append({
        "run_id": specification["run_id"], "head_sha": specification["head_sha"],
        "workflow": specification["workflow"], "url": url,
        "status": run["status"], "conclusion": run["conclusion"],
        "targets": specification["targets"], "cancel_requested": False,
    })

accepted = set()
held = set()
try:
    for specification, record in zip(package["superseded_runs"], snapshots):
        if record["status"] == "queued":
            _, current = read_run(specification)
            record.update(status=current["status"], conclusion=current["conclusion"])
        if record["status"] == "queued":
            request = urllib.request.Request(
                record["url"] + "/cancel", data=b"", headers=headers, method="POST"
            )
            try:
                with opener.open(request, timeout=30) as response:
                    assert response.status == 202
                record["cancel_requested"] = True
            except urllib.error.HTTPError as error:
                if error.code != 409:
                    raise
                _, current = read_run(specification)
                assert current["status"] != "queued"
                record.update(status=current["status"], conclusion=current["conclusion"])
        if record["cancel_requested"]:
            print(json.dumps(record), flush=True)
            continue
        if record["status"] != "completed":
            same_inputs = [path for path in specification["targets"] if same_closure(path, specification)]
            held.update(same_inputs)
            record["held_same_closure_targets"] = same_inputs
        elif record["conclusion"] not in ("cancelled", "skipped", "startup_failure"):
            try:
                checked = accepted_targets(record["url"], specification, record)
            except (OSError, TimeoutError, ValueError) as error:
                same_inputs = [path for path in specification["targets"] if same_closure(path, specification)]
                held.update(same_inputs)
                record["unreadable_prior_logs"] = str(error)
                record["held_same_closure_targets"] = same_inputs
            else:
                accepted.update(checked)
                record["accepted_identical_targets"] = sorted(checked)
        print(json.dumps(record), flush=True)
finally:
    report = {
        "observed_at": datetime.now(timezone.utc).isoformat(),
        "source_commit": package["source_commit"],
        "registered_manifest_sha256": package["registered_manifest_sha256"],
        "runs": snapshots,
        "accepted_identical_targets": sorted(accepted),
        "held_same_closure_targets": sorted(held),
    }
    (results / "superseded-checks.json").write_text(json.dumps(report, indent=2) + "\n")
selected = [path for path in targets if path not in accepted and path not in held]
(results / "selected-targets.txt").write_bytes("".join(path + "\n" for path in selected).encode("utf-8"))
(results / "registered-proof-tree.json").write_bytes(manifest_bytes)
print(json.dumps({"selected_targets": selected}), flush=True)
with open(os.environ["GITHUB_OUTPUT"], "a") as output:
    output.write("replay=" + str(bool(selected)).lower() + "\n")
