#!/usr/bin/env python3
"""Offline tests only: no network, no Lean, and no Git-ref changes."""
import ast
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import urllib.error
import urllib.request
from unittest.mock import patch
import yaml

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("host_auth_review", ROOT / "run_auth.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
CASES = []


def check(name, function):
    function()
    CASES.append({"name": name, "passed": True})


def rejects(function):
    try:
        function()
    except (ValueError, KeyError, TypeError):
        return
    raise AssertionError("Expected rejection")


def same(value, expected):
    assert value == expected, (value, expected)


request = module.read_json(ROOT / "request.json")
check("inert request validates only in static mode", lambda: module.validate_request(request, allow_disabled=True))
check("inert request refuses execution", lambda: rejects(lambda: module.validate_request(request)))
enabled = copy.deepcopy(request)
enabled.update(enabled=True, status="READY_AFTER_NATIVE_SUCCESS")
check("enabling only the reviewed status fields is valid", lambda: module.validate_request(enabled))
for field, value in [("reader_require_pass", False), ("fresh_lean_execution", True), ("full_zip_required", False)]:
    mutant = copy.deepcopy(enabled)
    mutant["execution"][field] = value
    check("request rejects " + field + " change", lambda m=mutant: rejects(lambda: module.validate_request(m)))

actual = ROOT.parent / "runs" / "49248379289-1"
run = module.read_json(actual / "run.json")
jobs = module.read_json(actual / "jobs.json")
artifacts = module.read_json(actual / "artifacts-raw.json")
# The attempt fixture copies actual terminal run fields. The hosted job separately
# retrieves the actual immutable-attempt endpoint; this test does not claim that.
baseline = [run, copy.deepcopy(run), jobs, artifacts]
check("actual local terminal metadata agrees with exact target", lambda: module.validate_metadata(*baseline))


def bad_metadata(index, updater):
    values = copy.deepcopy(baseline)
    updater(values[index])
    module.validate_metadata(*values)


mutations = [
    ("failed native run", 0, lambda x: x.update(conclusion="failure")),
    ("later attempt", 0, lambda x: x.update(run_attempt=2)),
    ("wrong attempt head", 1, lambda x: x.update(head_sha="0" * 40)),
    ("wrong workflow", 0, lambda x: x.update(workflow_id=1)),
    ("failed job", 2, lambda x: x["jobs"][0].update(conclusion="failure")),
    ("truncated job inventory", 2, lambda x: x.update(total_count=2)),
    ("truncated artifact inventory", 3, lambda x: x.update(total_count=99)),
    ("wrong artifact digest", 3, lambda x: x["artifacts"][0].update(digest="sha256:" + "0" * 64)),
    ("expired artifact", 3, lambda x: x["artifacts"][0].update(expired=True)),
    ("wrong artifact run", 3, lambda x: x["artifacts"][0]["workflow_run"].update(id=1)),
]
for name, index, mutate in mutations:
    check("metadata rejects " + name, lambda i=index, m=mutate: rejects(lambda: bad_metadata(i, m)))

compact = module.read_json(ROOT.parent / "contract-review" / "v2-compact-authentication.json")
check("compact-only result cannot become host acceptance", lambda: rejects(lambda: module.validate_full_report(compact)))
full_fixture = copy.deepcopy(compact)
full_fixture.update(status=module.FINAL_STATUS, full_binary_payloads_authenticated=True,
                    original_zip_bytes_authenticated=True, full_artifact=copy.deepcopy(module.ARTIFACTS["full"]))
check("full-report schema matches the frozen reader", lambda: module.validate_full_report(full_fixture))
for field, value in [("complete", False), ("failure", "synthetic failure"),
                     ("full_binary_payloads_authenticated", False), ("upstream_official_acceptance", True)]:
    mutant = copy.deepcopy(full_fixture)
    mutant[field] = value
    check("full-report rejects " + field + " mismatch", lambda m=mutant: rejects(lambda: module.validate_full_report(m)))


class Body:
    def __init__(self, data, size, status=200, encoding="identity", url="https://blob.example.test/archive?sig=PRIVATE_SIGNED_URL"):
        self.stream = io.BytesIO(data)
        self.status = status
        self.headers = {"Content-Length": str(size), "Content-Encoding": encoding}
        self.url = url

    def read(self, count):
        return self.stream.read(min(count, 3))

    def geturl(self):
        return self.url

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()

    def close(self):
        self.stream.close()


def transport_case(kind="valid"):
    data = b"passive archive data"
    expected = {"id": 91, "name": "fake", "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
    token = "NEVER_EXPORT_TEST_TOKEN"
    seen = []
    class Api:
        def open(self, request, timeout):
            seen.append((request, timeout))
            assert request.full_url == "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/91/zip"
            assert request.get_header("Authorization") == "Bearer " + token
            if kind == "api-direct-200":
                return Body(data, len(data))
            location = "https://blob.example.test/archive?sig=PRIVATE_SIGNED_URL"
            if kind == "api-http-location":
                location = "http://blob.example.test/PRIVATE_SIGNED_URL"
            if kind == "api-credential-location":
                location = "https://user:secret@blob.example.test/PRIVATE_SIGNED_URL"
            status = 403 if kind == "api-denied" else 302
            raise urllib.error.HTTPError(request.full_url, status, "synthetic", {"Location": location}, io.BytesIO())
    class Download:
        def open(self, request, timeout):
            seen.append((request, timeout))
            assert not request.has_header("Authorization")
            assert token not in str(request.headers)
            contents = data
            if kind == "short-body":
                contents = data[:-1]
            elif kind == "extra-body":
                contents = data + b"!"
            elif kind == "wrong-body-digest":
                contents = b"X" + data[1:]
            body = Body(contents, len(data), status=206 if kind == "partial-status" else 200,
                        encoding="gzip" if kind == "encoded-body" else "identity",
                        url="http://blob.example.test/PRIVATE_SIGNED_URL" if kind == "final-http-url" else
                            "https://blob.example.test/archive?sig=PRIVATE_SIGNED_URL")
            if kind == "wrong-content-length":
                body.headers["Content-Length"] = str(len(data) + 1)
            return body
    openers = []
    def factory(handler):
        openers.append(type(handler).__name__)
        return Api() if isinstance(handler, module.NoRedirect) else Download()
    with tempfile.TemporaryDirectory(prefix="transport-", dir=ROOT / "review") as folder:
        folder = Path(folder)
        with patch.object(module, "ARTIFACTS", {"text": expected}), patch.object(module.urllib.request, "build_opener", factory):
            if kind == "valid":
                module.download_artifact("text", token, folder / "download.zip", folder)
                same((folder / "download.zip").read_bytes(), data)
                same(openers, ["NoRedirect", "HTTPSOnlyRedirect"])
                assert len(seen) == 2
            else:
                rejects(lambda: module.download_artifact("text", token, folder / "download.zip", folder))
        receipt = (folder / "download-text.json").read_text()
        assert token not in receipt and "PRIVATE_SIGNED_URL" not in receipt
        same(json.loads(receipt)["complete"], kind == "valid")


for scenario in ["valid", "api-direct-200", "api-http-location", "api-credential-location", "api-denied",
                 "short-body", "extra-body", "wrong-body-digest", "partial-status", "encoded-body",
                 "final-http-url", "wrong-content-length"]:
    check("credential-isolated transfer " + scenario, lambda s=scenario: transport_case(s))

redirect = module.HTTPSOnlyRedirect()
check("redirect handler rejects HTTPS downgrade", lambda: rejects(lambda: redirect.redirect_request(
    urllib.request.Request("https://blob.example.test/a"), None, 302, "", {}, "http://blob.example.test/b")))
check("redirect handler rejects unexpected credential", lambda: rejects(lambda: redirect.redirect_request(
    urllib.request.Request("https://blob.example.test/a", headers={"Authorization": "Bearer TEST"}),
    None, 302, "", {}, "https://blob.example.test/b")))


def recorder_failure():
    with tempfile.TemporaryDirectory(prefix="command-", dir=ROOT / "review") as folder:
        folder = Path(folder)
        report = {"commands": []}
        recorder = module.Recorder(folder, report)
        rejects(lambda: recorder.run("failed", ["/bin/sh", "-c", "printf observed; printf rejected >&2; exit 7"], folder, {}, 5))
        record = module.read_json(folder / "failed.command.json")
        same(record["exit_code"], 7)
        same((folder / "failed.stdout").read_bytes(), b"observed")
        same((folder / "failed.stderr").read_bytes(), b"rejected")
        assert record["completed"] is True


check("nonzero authentication command retains exact raw streams and fails", recorder_failure)
workflow = yaml.load((ROOT / "workflow.inert.yml").read_text(), Loader=yaml.BaseLoader)
check("workflow grants only read permissions", lambda: same(workflow["permissions"], {"contents": "read", "actions": "read"}))
job = workflow["jobs"]["authenticate-original-full-artifact"]
steps = job["steps"]
check("workflow has no continue-on-error step", lambda: same(any("continue-on-error" in step for step in steps), False))
check("failure evidence is always uploaded", lambda: same(steps[-1]["if"], "${{ always() }}"))
check("large ZIP download directory is excluded from upload", lambda: same(steps[-1]["with"]["path"], "${{ runner.temp }}/e107-artifact-auth-v2"))
checkouts = [step for step in steps if "uses" in step and step["uses"].startswith("actions/checkout@")]
check("all checkouts are immutable and credentials are not persisted", lambda: same(
    [(step["with"]["ref"], step["with"]["persist-credentials"]) for step in checkouts],
    [("__AUTH_PACKET_COMMIT__", "false"), (module.TARGET["head_sha"], "false"), (module.TARGET["source_head"], "false")]))

for index, step in enumerate(steps):
    if "run" in step:
        result = subprocess.run(["bash", "-n"], input=step["run"], text=True, capture_output=True)
        check("bash syntax step " + str(index), lambda r=result: same((r.returncode, r.stdout, r.stderr), (0, "", "")))
for name in ["run_auth.py", "authenticate_root_gate_v2.py", "review/test_host_auth.py"]:
    check("Python syntax " + name, lambda n=name: ast.parse((ROOT / n).read_text(), filename=n))
check("every request code pin matches exact current bytes", lambda: same(
    {name: module.identity((ROOT / name).read_bytes()) for name in request["code"]}, request["code"]))
check("workflow driver pin matches exact driver", lambda: same(job["env"]["AUTH_DRIVER_SHA256"], request["code"]["run_auth.py"]["sha256"]))

report = {"schema": "e107-host-auth-v2-offline-preflight", "complete": True, "passed": len(CASES), "checks": CASES,
          "network_requests": 0, "lean_commands": 0, "git_ref_changes": 0,
          "actual_full_artifact_authenticated": False,
          "source": {name: module.identity((ROOT / name).read_bytes()) for name in
                     ["run_auth.py", "request.json", "workflow.inert.yml", "authenticate_root_gate_v2.py", "lean-module.cpp", "review/test_host_auth.py"]},
          "actual_metadata_fixtures": {name: module.identity((actual / name).read_bytes()) for name in ["run.json", "jobs.json", "artifacts-raw.json"]},
          "note": "Synthetic transport/full-report fixtures test rejection and schema only; they are not native acceptance evidence."}
(ROOT / "review" / "static-preflight.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"complete": True, "passed": len(CASES), "network_requests": 0, "lean_commands": 0}))
