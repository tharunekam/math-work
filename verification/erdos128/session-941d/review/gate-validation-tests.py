#!/usr/bin/env python3
"""Local gate parser checks against authenticated ZIPs; never runs Lean or publishes."""
import argparse
import copy
import io
import json
from pathlib import Path
import stat
import sys
import warnings
import zipfile

ap = argparse.ArgumentParser()
ap.add_argument("--harness", required=True)
ap.add_argument("--artifacts", required=True)
ap.add_argument("--context", required=True)
ap.add_argument("--output", required=True)
args = ap.parse_args()
sys.path.insert(0, str(Path(args.harness).resolve()))
import gate_validation as g
import archive_gate as writer

root = Path(args.artifacts)
context = json.loads(Path(args.context).read_bytes())
payloads = {s["id"]: (root / (str(s["id"]) + ".zip")).read_bytes() for s in g.ARTIFACTS}
pins, request = g.control_inputs()
tests = []

def passed(name, detail=None):
    tests.append({"name": name, "result": "PASS", **({"detail": detail} if detail else {})})

def rejected(name, fn):
    try:
        fn()
    except g.GateError as error:
        passed(name, str(error))
    else:
        raise AssertionError("accepted invalid fixture: " + name)

real = g.validate_all(payloads, context)
passed("all_thirteen_authentic_archives", real["counts"])
spec = next(s for s in g.ARTIFACTS if s["index"] is None)
with zipfile.ZipFile(io.BytesIO(payloads[spec["id"]])) as z:
    original = {n: z.read(n) for n in z.namelist()}
bad = dict(payloads)
bad[spec["id"]] = bad[spec["id"]][:-1] + bytes([bad[spec["id"]][-1] ^ 1])
rejected("reject_pinned_zip_byte_mutation", lambda: g.validate_all(bad, context))

def rewrite_indexes(files):
    for prefix in ("gpath-environment", "gpath-evidence"):
        members = {n[len(prefix)+1:]: data for n,data in files.items()
                   if n.startswith(prefix+"/") and n != prefix+"/SHA256SUMS"}
        files[prefix+"/SHA256SUMS"] = "".join(g.sha(data)+"  "+n+"\n"
                                             for n,data in sorted(members.items())).encode()

def fixture(mutator):
    files = dict(original)
    mutator(files)
    rewrite_indexes(files)
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED) as z:
        for n,data in files.items():
            z.writestr(n,data)
    raw = stream.getvalue()
    pin = dict(spec, size=len(raw), sha256=g.sha(raw))
    bundle = g.Bundle(pin, raw)
    bundle.indexes()
    runtime, runtime_raw, _ = g.environment(bundle,pins)
    g.proof(bundle,pins,request,runtime,runtime_raw)
    bundle.finish()

def obj(files,name):
    return json.loads(files[name])

def save(files,name,value):
    files[name]=g.json_bytes(value)

def change_command(files, change):
    name="gpath-evidence/commands.json"
    value=obj(files,name); change(value); save(files,name,value)

def weak_flag(files):
    def change(records):
        argv=records[1]["command"]
        argv[argv.index("-DwarningAsError=true")]="-DwarningAsError=false"
    change_command(files,change)
rejected("reject_non_strict_compile_flags", lambda:fixture(weak_flag))

def bad_marker(files):
    name="gpath-evidence/commands.json"; records=obj(files,name)
    record=next(r for r in records if r["label"].startswith("kernel-"))
    raw=b"replaying WrongModule\n"
    files["gpath-evidence/"+record["stdout"]["path"]]=raw
    record["stdout"].update(g.binding(raw)); save(files,name,records)
rejected("reject_wrong_normal_kernel_marker", lambda:fixture(bad_marker))

def nonempty_compile(files):
    name="gpath-evidence/commands.json"; records=obj(files,name)
    record=records[1]; raw=b"warning: fixture diagnostic\n"
    files["gpath-evidence/"+record["stderr"]["path"]]=raw
    record["stderr"].update(g.binding(raw)); save(files,name,records)
rejected("reject_strict_compiler_diagnostic",lambda:fixture(nonempty_compile))

def wrong_source(files):
    for name in ("gpath-evidence/result.json","gpath-evidence/progress.json"):
        value=obj(files,name);value["source_commit"]="0"*40;save(files,name,value)
rejected("reject_wrong_proof_source_commit",lambda:fixture(wrong_source))

def missing_module(files):
    for name in ("gpath-evidence/result.json","gpath-evidence/progress.json"):
        value=obj(files,name);value["kernel_modules"].pop();save(files,name,value)
rejected("reject_incomplete_custom_module_coverage",lambda:fixture(missing_module))

def nonzero(files):
    change_command(files,lambda records:records[-1].update(exit_code=1))
rejected("reject_nonzero_recorded_command",lambda:fixture(nonzero))

def changed_source(files):
    name=next(n for n in files if n.startswith("gpath-evidence/compiled-sources/"))
    files[name]+=b"\n-- changed fixture bytes\n"
rejected("reject_changed_compiled_source_bytes",lambda:fixture(changed_source))

def extra_axiom(files):
    name="gpath-evidence/commands.json"; records=obj(files,name); record=records[-1]
    path="gpath-evidence/"+record["stdout"]["path"]
    before=files[path]; after=before.replace(b"Quot.sound]",b"Quot.sound, unapprovedAxiom]",1)
    assert after != before
    files[path]=after;record["stdout"].update(g.binding(after));save(files,name,records)
rejected("reject_unapproved_final_axiom",lambda:fixture(extra_axiom))

def wrong_plan(files):
    files["gpath-evidence/reuse/original-plan.json"]+=b"\n"
rejected("reject_original_plan_digest_change",lambda:fixture(wrong_plan))

def malformed_zip(name,mode):
    stream=io.BytesIO()
    with zipfile.ZipFile(stream,"w") as z:
        entry=zipfile.ZipInfo(name);entry.create_system=3;entry.external_attr=(mode|0o600)<<16
        z.writestr(entry,b"fixture")
    raw=stream.getvalue()
    return lambda:g.Bundle(dict(spec,size=len(raw),sha256=g.sha(raw)),raw)
rejected("reject_zip_path_traversal",malformed_zip("../escape",stat.S_IFREG))
rejected("reject_zip_symlink",malformed_zip("gpath-evidence/link",stat.S_IFLNK))
rejected("reject_unapproved_redirect_host",lambda:writer.safe_storage_url("https://example.invalid/zip"))
rejected("reject_non_https_redirect",lambda:writer.safe_storage_url("http://example.invalid/zip"))

class CapturedAPI:
    def context(self):
        return context
    def download(self,spec):
        return payloads[spec["id"]]
class EmptyMirror:
    def read(self,*args):
        raise AssertionError("unexpected existing artifact")
desired, receipt=writer.build_desired(CapturedAPI(),EmptyMirror(),{"entries":{}})
assert set(desired)==writer.ALLOWED_PATHS and len(desired)==15
for entry in g.ARTIFACTS:
    assert desired[writer.ZIP_PATHS[entry["id"]]] == payloads[entry["id"]]
assert receipt["counts"]==real["counts"]
passed("writer_builds_exact_zip_bytes_and_fixed_fifteen_path_set")
desired_again,receipt_again=writer.build_desired(CapturedAPI(),EmptyMirror(),{"entries":{}})
assert desired_again==desired and receipt_again==receipt
passed("validation_and_persistence_receipt_are_deterministic")

class CollisionMirror:
    def read(self,*args):
        raise AssertionError("different object ID must abort before reading")
snap={"entries":{next(iter(desired)):{"type":"blob","mode":"100644","sha":"0"*40}}}
rejected("reject_conflicting_existing_evidence",
         lambda:writer.missing_paths(CollisionMirror(),snap,desired))

report={
    "schema_version":1,"session_id":g.SESSION,"status":"PASS",
    "scope":"Authenticated-artifact parsing and targeted tampering checks; no Lean/kernel rerun, no remote publication.",
    "validator_binding":g.binding(Path(g.__file__).read_bytes()),
    "archiver_binding":g.binding(Path(writer.__file__).read_bytes()),
    "test_binding":g.binding(Path(__file__).read_bytes()),
    "authentic_artifact_count":13,"authentic_artifact_bytes":sum(s["size"] for s in g.ARTIFACTS),
    "recorded_gate_counts":real["counts"],"check_count":len(tests),"checks":tests,
    "pure_validation_receipt":g.binding(g.json_bytes(real)),
    "publication_receipt":g.binding(desired[writer.RECEIPT]),
    "publication_executed":False,
    "fixture_note":"Semantic tampering fixtures intentionally recalculate their outer ZIP pin/index so the inner gates are exercised. Production uses fixed artifact pins; the first mutation test checks that boundary separately.",
}
Path(args.output).write_bytes(g.json_bytes(report))
print(json.dumps({"status":"PASS","checks":len(tests),"gate_counts":real["counts"],
                  "publication_receipt":report["publication_receipt"]}))
