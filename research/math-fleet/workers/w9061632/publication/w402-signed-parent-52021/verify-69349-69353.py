import base64
import hashlib
import json
import subprocess
from pathlib import Path


here = Path(__file__).resolve().parent
workspace = here.parents[2]
def read(file):
    return json.loads(file.read_bytes())


envelope = read(here / "envelope.json")
registrations = read(here / "registry-rows.json")
by_path = {r["path"]: r for r in registrations["rows"]}
original_files = read(here / "original-files.json")
views = read(workspace / "w632/priority-0035/five/fresh-priority.json")
assert all(view["status"] == 200 for view in views)
assert views[0]["response"]["live"] and views[0]["response"]["enabled"]
earliest = views[0]["response"]["earliest"]
assert set(earliest) == set(by_path)
assert envelope["id"] == "873cbf36161af4127a9ab5de" and envelope["handle"] == "tharunekam"
assert envelope["state"] == "live" and envelope["accepted"] == 5 and not envelope["rejected"]
manifest = envelope["manifest"].encode()
file_lines = {line for line in envelope["manifest"].splitlines() if line.startswith("file ")}
assert len(file_lines) == 5
signature = envelope["signature"]
sig_digest = hashlib.sha256(base64.b64decode("".join(signature.strip().splitlines()[1:-1]), validate=True)).hexdigest()
(here / "envelope.sshsig").write_text(signature)
keys = (here / "public.keys").read_text().splitlines()
assert keys
(here / "allowed-signers").write_text("".join(f'tharunekam {k}\n' for k in keys))
verification = subprocess.run(["ssh-keygen", "-Y", "verify", "-f", str(here/"allowed-signers"),
    "-I", "tharunekam", "-n", "lefttosolve-submit", "-s", str(here/"envelope.sshsig")],
    input=manifest, capture_output=True, check=True).stdout.decode().strip()
ledger = {r["seq"]:r for r in read(here / "live-ledger.json")["receipts"]}
receipts = []
chain = []
for seq, row in enumerate(sorted(envelope["receipts"], key=lambda r:r["seq"]), 69349):
    assert seq == row["seq"] and row["state"] == "queued"
    target = row["path"]
    registered = by_path[target]
    src = original_files[registered["source"]].encode()
    receipt = original_files[registered["receipt"]].encode()
    verdict = json.loads(receipt)
    oldhash = hashlib.sha256(receipt).hexdigest()
    assert oldhash == registered["receipt_sha256"] and verdict["ok"]
    assert verdict["verdict"] == "accepted" and verdict["errors"] == []
    blob = hashlib.sha1(b"blob " + str(len(src)).encode() + b"\x00" + src).hexdigest()
    sha = hashlib.sha256(src).hexdigest()
    assert blob == registered["blob"] == row["gitBlob"] and sha == registered["sha256"] == row["sha256"]
    assert earliest[target] == {"seq":seq, "handle":row["handle"], "receivedAt":row["receivedAt"]}
    line = ledger[seq]["line"]
    assert row["entryHash"] == ledger[seq]["entryHash"] == hashlib.sha256(line.encode()).hexdigest()
    assert line.split() == ["r1",str(seq),row["receivedAt"],"tharunekam",target,blob,sha,envelope["id"],sig_digest,row["prevHash"]]
    if receipts:
        assert row["prevHash"] == receipts[-1]["entryHash"]
    assert f"file {target} {blob} {sha}" in file_lines
    chain.append(ledger[seq])
    receipts.append(dict(**row, sourceWorker=registered["author_worker"], sourceBytes=len(src),
        checkedSource=registered["source"], sourceCommit=registered["source_commit"],
        originalStock=registered["receipt"], originalStockSha256=oldhash, checkerRun=registered["checker_run"], verdict="accepted"))
assert len(receipts) == 5 and receipts[-1]["seq"] == 69353
result = dict(schemaVersion=1, status="SUBMITTED", subject="Five W402 Erdős 64 reductions in the H3 subtree",
    checkedUTC=views[0]["read_at"], registry=registrations["commit"], readyBlob=registrations["readyGitBlob"],
    sourceWorkers=["w402"], signedEnvelope=envelope["id"], signedURL="https://lefttosolve.com/api/submissions/"+envelope["id"],
    completeEnvelopeFileCount=5, acceptedForIntake=5, rejectedAtIntake=envelope["rejected"], envelopeState=envelope["state"],
    signer=envelope["handle"], signatureCheck=verification, signatureDigest=sig_digest, manifest=envelope["manifest"],
    signature=signature, receipts=receipts, receiptChain=chain, officialQueue=dict(url=views[0]["url"],earliest=earliest,at=views[0]["read_at"]),
    publicPending=[dict(url=v["url"],asOf=v["response"]["asOf"],earliest=v["response"]["earliest"]) for v in views[1:]],
    physicalFiveCheck=dict(fork="tharunekam/open-math-agents", branch="verify/w402-h3-five-after-69298",
        namedHead="b1fd8a6e34863eced0d8994069b0a9570223d656", stockInput="812166ba14e37a969796e2414f3d6b593d7f4623",
        commonTree="401c104207ace3e686d77ec2e4c3e5004e02e55c", run=48194119872, job=147929289670,
        statusAtReadback="queued"))
(here/"signed-receipts-69349-69353.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
print(verification)
for row in receipts:
    print(row["seq"],row["gitBlob"],row["sourceBytes"],row["checkerRun"],row["state"])
