"""Bind signed receipt 38153 to the immutable source and raw clean checker verdict."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
SITE = "https://www.lefttosolve.com"
SEQ = 38153
SIGNER = "tharunekam"
NAMESPACE = "lefttosolve-submit"


def fetch(url):
    with urlopen(Request(url, headers={"User-Agent": "Mozilla/5.0"}), timeout=25) as r:
        return r.read()


def main():
    record = json.loads((HERE / "publisher-intake.json").read_bytes())["record"]
    raw = fetch(SITE + f"/r/{SEQ}")
    receipt = json.loads(raw)
    match = re.fullmatch(r"/api/submissions/([0-9a-f]{24})", receipt["submission"])
    if not match:
        raise ValueError("invalid public submission route")
    sid = match[1]
    envelope = fetch(SITE + receipt["submission"])
    submission = json.loads(envelope)
    assert (receipt["seq"], receipt["handle"], receipt["path"]) == (SEQ, SIGNER, record["path"])
    assert (submission["id"], submission["handle"]) == (sid, SIGNER)
    entries = [r for r in submission["receipts"] if r["seq"] == SEQ]
    assert len(entries) == 1
    e = entries[0]
    assert (e["path"], e["gitBlob"], e["sha256"]) == (record["path"], record["blob"], record["sha256"])
    assert (e["entryHash"], e["receivedAt"]) == (receipt["entryHash"], receipt["receivedAt"])
    assert receipt["line"].split() == [
        "r1", str(SEQ), e["receivedAt"], SIGNER, record["path"],
        e["gitBlob"], e["sha256"], sid, e["sigDigest"], e["prevHash"]]
    assert e["entryHash"] in {sha256((receipt["line"] + suffix).encode()).hexdigest() for suffix in ("", "\n")}
    manifest = submission["manifest"]
    assert f"file {e['path']} {e['gitBlob']} {e['sha256']}" in manifest.splitlines()
    with tempfile.TemporaryDirectory(dir=HERE) as work:
        sig = Path(work) / "signature"
        sig.write_text(submission["signature"])
        checked = subprocess.run(["ssh-keygen", "-Y", "check-novalidate", "-n", NAMESPACE, "-s", sig],
                                 input=manifest.encode(), capture_output=True, check=True)
        signature_output = (checked.stdout + checked.stderr).decode().strip()
    result = {
        "status": "SUBMITTED", "scope": "First of two publication stages for the finite H4 step",
        "problem_id": record["path"].removeprefix("reductions/").removesuffix(".R1.lean"),
        "url": SITE + f"/r/{SEQ}", "submission": SITE + receipt["submission"], "sequence": SEQ,
        "received_at": e["receivedAt"], "receipt_state": receipt["state"], "entry_hash": e["entryHash"],
        "path": record["path"], "git_blob": e["gitBlob"], "source_sha256": e["sha256"],
        "official_clean_check": 47509561165, "central_intake": "772588e6bb6f4273ec01d0a078da31c474e5f66a",
        "canonical_readback": "f97ead2fcafe1e6643ad7760676cbe567e7fb1a4",
        "parent_canonical_at_readback": False, "fully_checked_source_files": 11, "file_receipts_in_this_record": 1,
        "dependent_files_awaiting_parent": 10, "submission_json_sha256": sha256(envelope).hexdigest(),
        "receipt_json_sha256": sha256(raw).hexdigest(), "signature_check": {
            "namespace": NAMESPACE, "exit_status": checked.returncode, "output": signature_output}}
    (HERE / "receipt-38153.json").write_bytes(raw)
    (HERE / "signed-submission.json").write_bytes(envelope)
    (HERE / "SUBMITTED.json").write_text(json.dumps(result, indent=2) + "\n")
    print(SIGNER, SEQ, sid, signature_output)


if __name__ == "__main__":
    main()
