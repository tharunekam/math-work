"""Advance only the existing W96/W9061606 endpoint PR after live release checks."""
import base64
import datetime
import hashlib
import json
import pathlib
import subprocess
import tempfile
import urllib.error
import urllib.parse
import urllib.request

UP = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"
WORK = "tharunekam/math-work"
BRANCH = "batch/erdos1191-bounded-endpoint-w9061602"
OLD = "8afef55b0ace2769886d542934cc06bd4feaa49a"
NEW = "c4408679f027f149a538b19532e0d8e19407f366"
BASE = "cc864d17179da1aac30a1bbccd68ea9e6732e9e8"
TREE = "3dc4224c0ebb356e59de61ba3a8b257578aca821"
WORK_COMMIT = "7559990f9b36e6f98402c81cb149e08213e241ae"
WORK_DIR = "research/math-fleet/workers/w9061606"
NAME = "Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1"
REDUCTION = "reductions/" + NAME + ".lean"
PROOF = "proofs/" + NAME + ".H1.lean"
ANCESTOR = "reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.lean"
DIGESTS = {
    REDUCTION: ("29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f", "ff371c011501904ee8c92efa96714c3bbf061ff84ac401d5a74716f8f02170a7"),
    PROOF: ("cdee8a947b5807285b0800bb85ff051c98c31737", "c19239dad954f005c0fcd7de814af62475f8909b0801e26a06ddc6978526e193")
}


def ensure(ok, message):
    if not ok:
        raise RuntimeError(message)


def command(*args, cwd=None, data=None):
    return subprocess.check_output(args, cwd=cwd, input=data)


def api(repository, endpoint):
    return json.loads(command("gh", "api", "repos/" + repository + "/" + endpoint))


def raw(url, missing=False):
    request = urllib.request.Request(url, headers={"User-Agent": "open-math-fleet-original-proof-release"})
    try:
        with urllib.request.urlopen(request, timeout=35) as reply:
            return reply.read()
    except urllib.error.HTTPError as exc:
        if missing and exc.code == 404:
            return None
        raise


def file_bytes(repository, ref, path, missing=False):
    return raw("https://raw.githubusercontent.com/" + repository + "/" + ref + "/" + path, missing)


def worker_bytes(path):
    resource = "contents/" + WORK_DIR + "/" + path + "?ref=" + WORK_COMMIT
    obj = api(WORK, resource)
    return base64.b64decode(obj["content"])


def canonical_checks():
    now = api(UP, "git/ref/heads/main")["object"]["sha"]
    tested = file_bytes(UP, BASE, ANCESTOR)
    current = file_bytes(UP, now, ANCESTOR)
    ensure(tested == current and tested, "canonical reduction prerequisite changed")
    for path in DIGESTS:
        ensure(file_bytes(UP, now, path, missing=True) is None, "canonical target already exists: " + path)
    return now


def filing_order():
    observations = {}
    for name, route, other in [
        ("signed", "queue", {}),
        ("pending_excluding_owner", "pending", {"by": "tharunekam"}),
        ("pending_including_owner", "pending", {"by": "longvvy"}),
    ]:
        params = {"view": "earliest", "paths": ",".join(DIGESTS), **other}
        url = "https://lefttosolve.com/api/" + route + "?" + urllib.parse.urlencode(params)
        body = json.loads(raw(url))
        ensure(isinstance(body.get("earliest"), dict), "missing filing index: " + name)
        if name == "signed":
            ensure(body.get("enabled") is True and body.get("live") is True, "signed service is offline")
        else:
            ensure(body.get("asOf"), "pending response lacks its time")
        observations[name] = body
        for path, row in body["earliest"].items():
            ensure(path in DIGESTS, "unexpected path returned by filing endpoint")
            # The owner already filed the parent reduction in its original PR.
            if name != "signed" and isinstance(row, dict):
                number = row.get("pr") or row.get("number") or row.get("prNumber")
                link = row.get("url") or row.get("html_url")
                if str(number) == "226118" or link == "https://github.com/" + UP + "/pull/226118":
                    continue
            raise RuntimeError("An earlier filing needs reconciliation: " + json.dumps([name,path,row]))
    return observations


def live_heads():
    pr = api(UP, "pulls/226118")
    ensure(pr["state"] == "open" and pr["base"]["ref"] == "main", "original PR or base changed")
    ensure(pr["head"]["repo"]["full_name"] == FORK and pr["head"]["ref"] == BRANCH, "wrong PR branch")
    return api(FORK, "git/ref/heads/" + BRANCH)["object"]["sha"], pr["head"]["sha"]


def native_push():
    # Reuse the original owner’s exact native Git reconstruction after a server-side failure.
    with tempfile.TemporaryDirectory() as work:
        root = pathlib.Path(work)
        canonical = root / "canonical"
        source = root / "worker"
        local = source / "clean-fork"
        local.mkdir(parents=True)
        inputs = json.loads(worker_bytes("clean-fork/inputs.json"))
        ensure(inputs["head"] == NEW and inputs["tree"] == TREE and inputs["base"] == BASE, "wrong worker inputs")
        for name in ["materialize.py", "inputs.json", "reduction.lean", "commit.txt"]:
            (local / name).write_bytes(worker_bytes("clean-fork/" + name))
        child = source / inputs["worker_source"]
        child.parent.mkdir(parents=True)
        child.write_bytes(worker_bytes(inputs["worker_source"]))
        def git(*args):
            return command("git", "-C", str(canonical), *args)
        command("git", "init", "--quiet", str(canonical))
        git("remote", "add", "origin", "https://github.com/" + UP + ".git")
        git("remote", "add", "submission", "https://github.com/" + FORK + ".git")
        git("config", "core.sparseCheckout", "true")
        spec = canonical / ".git/info/sparse-checkout"
        spec.write_text("/" + PROOF + "\n/" + REDUCTION + "\n")
        git("fetch", "--depth=1", "--filter=blob:none", "--no-tags", "origin", BASE)
        git("checkout", "--detach", "FETCH_HEAD")
        command("python3", "-I", str(local / "materialize.py"), cwd=root)
        ensure(git("rev-parse", "HEAD").decode().strip() == NEW, "unexpected native commit")
        ensure(git("rev-parse", "HEAD^2").decode().strip() == OLD, "original head is not a parent")
        for path, (blob, expected) in DIGESTS.items():
            source_bytes = git("show", "HEAD:" + path)
            ensure(git("rev-parse", "HEAD:" + path).decode().strip() == blob, "blob mismatch")
            ensure(hashlib.sha256(source_bytes).hexdigest() == expected, "source SHA-256 mismatch")
        ensure(live_heads() == (OLD, OLD), "branch or PR changed during materialization")
        canonical_checks()
        order = filing_order()
        print(json.dumps({"last_live_filing_order_before_git_push":order}),flush=True)
        # A normal push rejects divergence and cannot discard a concurrently added commit.
        git("-c", "credential.helper=", "-c", "credential.https://github.com.helper=!gh auth git-credential",
            "push", "submission", "HEAD:refs/heads/" + BRANCH)


def main():
    fork, pr = live_heads()
    if fork == NEW:
        print(json.dumps({"fork":fork,"public_pr":pr,"url":"https://github.com/" + UP + "/pull/226118"}))
        return
    ensure((fork, pr) == (OLD, OLD), "existing PR or fork changed")
    receipt = json.loads(worker_bytes("clean-fork/READY_FOR_PUBLISH.json"))
    ensure(receipt["target"] == NEW and receipt["expected_fork_head"] == OLD, "owner's handoff changed")
    accepted = {v["file"] for v in receipt["stock"]["stockVerdicts"]
                if v["verdict"] == "accepted" and v.get("errors") == []}
    ensure(accepted == set(DIGESTS), "both original stock verdicts are required")
    git_commit = api(FORK, "git/commits/" + NEW)
    ensure(git_commit["tree"]["sha"] == TREE and [p["sha"] for p in git_commit["parents"]] == [BASE, OLD],
           "tested tree or parent order changed")
    for path, (blob, expected) in DIGESTS.items():
        data = file_bytes(FORK, NEW, path)
        gitblob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        ensure(gitblob == blob and hashlib.sha256(data).hexdigest() == expected, "tested public fork mismatch")
    canon = canonical_checks()
    order = filing_order()
    print(json.dumps({"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
                      "canonical":canon,"filing_order":order,"original_fork":fork}),flush=True)
    ensure(live_heads() == (OLD,OLD), "existing fork or PR changed during live reads")
    try:
        command("gh","api","--method","PATCH","repos/"+FORK+"/git/refs/heads/"+BRANCH,
                "-f","sha="+NEW,"-F","force=false")
    except subprocess.CalledProcessError:
        actual_fork, actual_pr = live_heads()
        if actual_fork != NEW:
            ensure((actual_fork, actual_pr) == (OLD, OLD), "branch changed after the first request")
            native_push()
    actual_fork, actual_pr = live_heads()
    ensure(actual_fork == NEW, "named fork did not advance")
    print(json.dumps({"fork":actual_fork,"public_pr":actual_pr,
                      "url":"https://github.com/"+UP+"/pull/226118",
                      "public_head_updated":actual_pr == NEW}),flush=True)


if __name__ == "__main__":
    main()
