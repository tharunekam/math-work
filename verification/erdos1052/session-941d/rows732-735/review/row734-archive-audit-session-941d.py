import hashlib, io, json, re, tarfile, urllib.request
from pathlib import PurePosixPath
def require(ok, message):
    if not ok:
        raise RuntimeError(message)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
url = "https://raw.githubusercontent.com/tharunekam/math-work/ebe513a65627eff6bd2366a7c6bf9428c99c6ec8/verification/erdos1052/session-941d/rows732-735/row734/receipts/run-49250474894-attempt-1/run-49250474894-attempt-1-complete.tar.gz"
with urllib.request.urlopen(url, timeout=60) as response:
    raw = response.read(4999038)
require(len(raw) == 4999037, "archive byte count")
require(sha(raw) == "f0820f4867786efb9f6ea0ddd10ae929a5764d5c5ecd163278e1cbf9775de61f", "archive SHA256")
require(blob(raw) == "4507e5972e514d0ef02bc794964bcc68e910670c", "archive Git blob")
files = {}
total = 0
with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
    members = archive.getmembers()
    require(len(members) < 2000, "archive member bound")
    for member in members:
        path = PurePosixPath(member.name)
        require(not path.is_absolute() and ".." not in path.parts, "archive path")
        if member.isdir():
            continue
        require(member.isfile() and member.name not in files, "nonregular or duplicate member")
        total += member.size
        require(member.size <= 100000000 and total <= 512000000, "archive expansion bound")
        data = archive.extractfile(member).read()
        require(len(data) == member.size, "member size")
        files[member.name] = data
index_counts = {}
for prefix in ("verification/", "generation/"):
    index = files[prefix + "SHA256SUMS"].decode()
    expected = {}
    for line in index.splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match is not None, "checksum line")
        digest, name = match.groups()
        require(name not in expected, "duplicate checksum")
        expected[name] = digest
    actual = {n[len(prefix):] for n in files if n.startswith(prefix) and PurePosixPath(n).name != "SHA256SUMS"}
    require(set(expected) == actual, "checksum member coverage: " + prefix)
    for name, digest in expected.items():
        require(sha(files[prefix + name]) == digest, "member digest: " + prefix + name)
    index_counts[prefix] = len(expected)
for name, expected in {
    "result.json": "626eac367124c952416a2c24280af70a1d0f135f7b5573cbadfa5af8b5c863f5",
    "commands.json": "4cee186fe4903c0a72cb12de49cc61ea83a0629386241118ffed8b14a38b3324",
    "SHA256SUMS": "007e5ac4f92e3133fbce816f1046d262a9f46c5b5bba08918ec5c230e534c87b"
}.items():
    require(sha(files["verification/" + name]) == expected, "exported receipt mismatch: " + name)
result = json.loads(files["verification/result.json"])
commands = json.loads(files["verification/commands.json"])
manifest_raw = files["verification/source-manifest.json"]
manifest = json.loads(manifest_raw)
require(result["status"] == "passed" and result["commands_total"] == result["commands_passed"] == len(commands) == 135, "verifier verdict")
require(result["source_commit"] == manifest["source_commit"] == "95bfc60bb87bf510f08ad016c6b71fffd3df1575", "source commit")
require(result["runner_sha256"] == sha(files["verification/verify.py"]) == "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044", "unchanged verifier")
require(sha(manifest_raw) == result["source_manifest_sha256"] == "67e58a30115f0e8e726e7d239d2423ffbdfb7cb107f8a27217772179ac1f35dd", "manifest digest")
require(len(manifest["sources"]) == 66 and len(manifest["inputs"]) == 1 and len(manifest["axiom_targets"]) == 86, "source/target count")
for item in manifest["sources"] + manifest["inputs"]:
    data = files["verification/project/" + item["path"]]
    require(len(data) == item["bytes"] and sha(data) == item["sha256"] and blob(data) == item["git_blob"], "source binding: " + item["path"])
for item in result["objects"]:
    data = files["verification/project/" + item["path"]]
    require(len(data) == item["bytes"] and sha(data) == item["sha256"], "object binding: " + item["path"])
for i, command in enumerate(commands):
    require(command["index"] == i and command["status"] == "passed" and command["exit_code"] == 0 and command["failure_reason"] is None, "command status")
    require(command["rss_limit_mib"] == 3500 and command["elapsed_seconds"] <= command["timeout_seconds"], "command resource limit")
    require(set(command["environment"]) == {"PATH","LEAN_PATH","LANG","LC_ALL","TMPDIR"}, "command environment")
    for stream in ("stdout", "stderr", "resources"):
        spec = command[stream]
        data = files["verification/" + spec["path"]]
        require(len(data) == spec["bytes"] and sha(data) == spec["sha256"], "raw stream binding")
    samples = [json.loads(line) for line in files["verification/" + command["resources"]["path"]].splitlines()]
    peak = max(sample["rss_bytes"] for sample in samples)
    require(peak == command["peak_sampled_group_rss_bytes"] and peak <= 3500 * 1048576, "raw sampled RSS")
    require(command["stderr"]["bytes"] == 0, "stderr")
for item in manifest["sources"]:
    module = item["module"]
    compiled = next(c for c in commands if c["label"] == "compile-" + module)
    replay = next(c for c in commands if c["label"] == "kernel-" + module)
    require(compiled["stdout"]["bytes"] == 0, "ordinary compile stdout")
    require(compiled["argv"][1:6] == ["--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"], "strict compile flags")
    require(compiled["timeout_seconds"] == replay["timeout_seconds"] == 300, "timeout gates")
    require(replay["argv"][1:] == ["--verbose",module], "kernel replay command")
    require(files["verification/" + replay["stdout"]["path"]].decode().strip() == "replaying " + module, "raw kernel replay confirmation")
audit = next(c for c in commands if c["label"] == "compile-axiom-audit")
text = files["verification/" + audit["stdout"]["path"]].decode()
pattern = re.compile(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]|'([^'\n]+)' does not depend on any axioms", re.MULTILINE)
reports = {}
for match in pattern.finditer(text):
    name = match.group(1) or match.group(3)
    require(name not in reports, "duplicate axiom declaration")
    axioms = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
    require(set(axioms) <= {"propext","Classical.choice","Quot.sound"}, "unapproved axiom")
    reports[name] = {"declaration": name, "axioms": axioms}
require(set(reports) == set(manifest["axiom_targets"]) and "sorryAx" not in text, "axiom target set")
require([reports[name] for name in manifest["axiom_targets"]] == result["axiom_reports"], "raw axiom receipt agreement")
for side in ("runtime_before","runtime_after"):
    require(result[side]["status"] == "passed", "runtime before/after")
require(sha(files["verification/runtime-manifest.json"]) == result["runtime_manifest_sha256"], "runtime manifest bytes")
generation = json.loads(files["generation/result.json"])
require(generation["status"] == "generated_unverified" and generation["proof_acceptance"] is False and generation["row"] == 734 and generation["segment_count"] == 60, "generation boundary")

require(result["claim_commit"] == "67914ce503049b0b75128d492ba68a66b16e4847", "exact original packet claim")
require(result["sources_before"] == result["sources_after"] == result["snapshot_sources_after"], "unchanged before/after/snapshot sources")
require(len(result["objects"]) == len(manifest["sources"]) + 1 == 67, "all proof and audit objects retained")
strict = ["--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"]
require(audit["argv"][1:6] == strict, "strict axiom audit flags")
audit_replay = next(c for c in commands if c["label"] == "kernel-axiom-audit")
require(audit_replay["argv"][1:] == ["--verbose","VerificationAxiomAudit"], "audit kernel command")
require(files["verification/" + audit_replay["stdout"]["path"]].decode().strip() == "replaying VerificationAxiomAudit", "audit raw kernel replay")
require(audit["timeout_seconds"] == audit_replay["timeout_seconds"] == 300, "audit timeouts")
expected_runtime = {
    "compiler_commit":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "release_sha256":"890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
    "toolchain":"leanprover/lean4:v4.33.1",
    "binary_sha256":{
        "bin/lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
        "bin/leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"
    }
}
for side in ("runtime_before","runtime_after"):
    for key, value in expected_runtime.items():
        require(result[side][key] == value, "exact runtime identity: " + side + "/" + key)
require({k:v for k,v in result["runtime_before"].items() if k != "checked_utc"} == {k:v for k,v in result["runtime_after"].items() if k != "checked_utc"}, "unchanged runtime inventory")
version = next(c for c in commands if c["label"] == "compiler-version")
require(files["verification/" + version["stdout"]["path"]].decode().strip() == result["compiler_version"], "actual compiler version stdout")
require(result["compiler_version"] == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)", "exact compiler version")
audit_binding = result["axiom_audit_source"]
audit_data = files["verification/project/" + audit_binding["path"]]
require(len(audit_data) == audit_binding["bytes"] and sha(audit_data) == audit_binding["sha256"] and blob(audit_data) == audit_binding["git_blob"], "actual audit source bytes")
require(result["stock_checker_verdict"] is None and result["upstream_publication"] is None, "no whole-root/publication inference")

peak_command = max(commands, key=lambda c: c["peak_sampled_group_rss_bytes"])
print(json.dumps({
    "status":"INDEPENDENT_ARCHIVE_BYTE_AUDIT_PASSED",
    "scope":"Exact original packed-certificate row734 source-bound compiler/kernel/axiom receipt authentication; no new Lean execution",
    "session_id":"sess-20261214-0559-941d","run_id":49250474894,"job_id":151518973467,
    "archive_sha256":sha(raw),"archive_git_blob":blob(raw),"archive_bytes":len(raw),
    "regular_members":len(files),"uncompressed_regular_bytes":total,"checksum_coverage":index_counts,
    "source_modules":len(manifest["sources"]),"original_inputs":len(manifest["inputs"]),
    "objects_authenticated":len(result["objects"]),"commands_authenticated":len(commands),
    "raw_axiom_reports_authenticated":len(reports),
    "max_sampled_rss_bytes":peak_command["peak_sampled_group_rss_bytes"],
    "max_sampled_rss_mib":peak_command["peak_sampled_group_rss_bytes"]/1048576,
    "max_rss_command":peak_command["label"],
    "source_commit":result["source_commit"],"receipt_commit":"ebe513a65627eff6bd2366a7c6bf9428c99c6ec8",
    "kernel_semantics":result["kernel_replay_semantics"],
    "claim":"row734 position, original packed Boolean acceptance and semantic closure have passed the recorded exact pinned verifier"
}, indent=2))
