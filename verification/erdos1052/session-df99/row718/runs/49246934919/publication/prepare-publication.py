#!/usr/bin/env python3
"""Prepare only already-authenticated row718 sources and complete evidence for Git publication."""
from __future__ import annotations
from pathlib import Path, PurePosixPath
import hashlib, json, zipfile, datetime, base64
WORK = Path("/workspace/scratch/81a636f26174/recovery2-df99/row718")
STAGE = WORK / "publication-payload"
PREFIX = "verification/erdos1052/session-df99/row718/runs/49246934919"
OWNED = "lemmas/E1052SessionDf99/Row718/"
SESSION = "sess-20261214-0410-df99"
SCOPE = "h3_ordinary19961_row718_df99"
READER_SHA = "e38804c2f2fdfe315f54f224bfacb504a7ee211f0ae5c1e57e2d27ae18dbe3fc"
ZIP_SHA = "ef3fb4616e95aa90d6bc1185f3bfa3661911168109107cf52cbe2d0d8cd4664c"
files = {}
def fp(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def encoded(x):
    return (json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
def put(path, raw):
    rel = PurePosixPath(path)
    assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts
    assert path.startswith(OWNED) or path.startswith(PREFIX+"/")
    dest = STAGE / path
    dest.parent.mkdir(parents=True,exist_ok=True)
    if dest.exists():
        assert dest.read_bytes() == raw, "Different existing staged file: "+path
    else:
        dest.write_bytes(raw)
    assert path not in files, "Duplicate payload path"
    files[path] = fp(raw)
archive = (WORK/"original-artifact.zip").read_bytes()
assert len(archive)==5876698 and hashlib.sha256(archive).hexdigest()==ZIP_SHA
authraw = (WORK/"auth-001/authentication.json").read_bytes()
assert fp(authraw)["sha256"]=="2efa90b718bfb9ea5cd8de1c29629bfa2e9dba41ce5569e027c28e4dcd034786"
auth = json.loads(authraw)
assert auth["authentication_passed"] is True and auth["row718_triple_accepted"] is True
assert auth["checks"]["total"]==120778 and auth["checks"]["failed"]==[]
assert auth["reader"]["sha256"]==READER_SHA
execution = json.loads((WORK/"auth-001-execution.json").read_bytes())
assert execution["exit_code"]==0 and execution["stderr"]["bytes"]==0
assert execution["reader"]["sha256"]==READER_SHA
assert (WORK/"auth-001.stderr").read_bytes()==b""
with zipfile.ZipFile(WORK/"original-artifact.zip") as z:
    assert len(z.infolist())==len(set(z.namelist()))==362
    assert "controls/.github/workflows/e1052-row718-df99.yml" in z.namelist()
    controller=json.loads(z.read("controller-receipt.json"))
    result=json.loads(z.read("proof/result.json"))
    manifest=json.loads(z.read("proof/source-manifest.json"))
    commands=json.loads(z.read("proof/commands.json"))
    assert controller["success"] is True and result["status"]=="passed"
    assert controller["scope"]==result["scope"]==manifest["scope"]==SCOPE
    assert controller["expected_counts"]=={"axiom_reports":50,"commands":69,"literal_contracts":3,"modules":33,"segments":27}
    assert len(manifest["sources"])==33 and manifest["source_commit"] is None
    assert len(commands)==69 and all(x["status"]=="passed" and x["exit_code"]==0 for x in commands)
    owned=[x for x in manifest["sources"] if x["path"].startswith(OWNED)]
    assert len(owned)==29
    for entry in owned:
        raw=z.read("generated-sources/"+entry["path"])
        assert raw==z.read("proof/project/"+entry["path"])
        assert all(fp(raw)[k]==entry[k] for k in fp(raw))
        put(entry["path"],raw)
    for original,name in [
        ("controller-receipt.json","controller-receipt.json"),
        ("proof/result.json","proof-result.json"),
        ("proof/commands.json","commands.json"),
        ("proof/source-manifest.json","source-manifest.json"),
        ("export-manifest.json","original-export-manifest.json")]:
        put(PREFIX+"/"+name,z.read(original))
put(PREFIX+"/original-artifact.zip",archive)
support = [
    ("download-receipt.json","download-receipt.json"),
    ("initial-artifact-inspection.json","initial-artifact-inspection.json"),
    ("authenticate_row718.py","authentication/authenticate.py"),
    ("api-snapshot.json","authentication/api-snapshot.json"),
    ("reader-final-delta.json","authentication/reader-final-delta.json"),
    ("auth-001/authentication.json","authentication/authentication.json"),
    ("auth-001/checks.json.gz","authentication/checks.json.gz"),
    ("auth-001-execution.json","authentication/execution.json"),
    ("auth-001.stdout","authentication/stdout"),
    ("auth-001.stderr","authentication/stderr"),
    ("metadata/run.json","api/run-final.json"),
    ("metadata/jobs.json","api/jobs-final.json"),
    ("metadata/artifacts.json","api/artifacts-final.json"),
    ("freeze-native-readback.json","publication/freeze-native-readback.json"),
    ("activation-readback.json","publication/activation-readback.json"),
]
for local,name in support:
    put(PREFIX+"/"+name,(WORK/local).read_bytes())
put(PREFIX+"/publication/prepare-publication.py",Path(__file__).read_bytes())
stats = {
    "longest_command_seconds":max(x["elapsed_seconds"] for x in commands),
    "maximum_sampled_process_group_rss_bytes":max(x["peak_sampled_group_rss_bytes"] for x in commands),
    "total_command_seconds":sum(x["elapsed_seconds"] for x in commands)
}
completion = {
    "schema_version":1,"session_id":SESSION,"scope":SCOPE,
    "status":"PROVED_PENDING_DURABLE_PUBLICATION_READBACK",
    "claim_commit":"a2ea2ceeb20e9fa723ff287722237e1afbc03626",
    "inert_freeze_commit":"2f72b78b2394c88633f016bfc5fc123125db22a2",
    "activation_commit":"16fc18f645e4f699cf035bd1fe4715b70182b305",
    "run_id":49246934919,"run_attempt":1,"workflow_id":453218459,"job_id":151507105795,
    "artifact_id":16731119015,"artifact":fp(archive),"artifact_members":362,
    "original_source":{"commit":"61fa3e91347285df3e135ed9ecc204f34b9a0f56",
       "path":"lemmas/E1052H3Ced9/remaining/CellOrdinary19961.lean",
       "git_blob":"793d8d0294470c6fda8da6ce5c961cda84d351ca",
       "sha256":"11c939e6e6846d173c580ecb13f8c334c44388121c85730ff5bf799a6939f2a6",
       "bytes":1188,"packet_index":718,"table_index":645},
    "theorems":["E1052H3Ced9.Remaining.Ordinary19961."+n for n in ["position","accepted","closed"]],
    "closed_type":"(WitegForest.searchMode 19961 53 .ordinary).unresolved = 0",
    "assembly_import":"lemmas.E1052SessionDf99.Row718.Final",
    "counts":{"segments":27,"full_boundary_cursors":28,"source_modules":33,
       "strict_module_compilations":33,"independent_source_module_kernel_replays":33,
       "extra_axiom_audit_compile_and_kernel_pair":2,"commands":69,"axiom_reports":50,
       "literal_contracts":3,"native_objects":34,"owned_lean_modules":29},
    "allowed_axioms":["propext","Classical.choice","Quot.sound"],
    "statistics":stats,"actual_authentication":fp(authraw),
    "actual_authentication_checks":120778,"failed_authentication_checks":0,
    "actual_reader":fp((WORK/"authenticate_row718.py").read_bytes()),
    "actual_reader_execution":execution,
    "complete_original_zip_retained":True,"all_required_controls_inside_original_zip":True,
    "missing_file_supplements":0,"original_job_log_frames_authenticated":False,
    "actual_generated_source_commit_at_execution":None,
    "later_source_publication_commit":None,
    "release_condition":"Publish and immediately read back every exact file, then separately release only row718.",
    "whole_H3_proved":False,"registered_root_proved":False,
    "upstream_stock_checker_verdict":None,"upstream_PR":None,
    "no_new_Lean_execution_by_authenticator":True,"source_files":owned,
    "observed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat()
}
put(PREFIX+"/COMPLETION.json",encoded(completion))
readme = """# Authenticated original E1052 row718

The unchanged original ordinary19961 position, packed Boolean acceptance and searchMode19961/53/ordinary zero-unresolved conclusion passed the real Lean4.33.1 gate. The original names, complete certificate, table index645 and literal types are preserved without additional hypotheses.

All29 owned Lean modules are in lemmas/E1052SessionDf99/Row718/. Import lemmas.E1052SessionDf99.Row718.Final for the original public theorem triple. Twenty-seven fuel32 segments preserve every full cursor field and terminate at exactly([],0), including implicit zero opcodes. The frozen numeric/residual/adapter inputs remain unchanged.

Actual run49246934919, attempt1, job151507105795, at activation16fc18f645e4f699cf035bd1fe4715b70182b305 passed33 strict source compiles,33 separate kernel replays, the additional axiom-audit pair,69 commands,50 standard-only named axiom reports and three independent literal contracts. See the complete original proof-result, commands and source manifest and original ZIP, all retained unchanged.

The final data-only reader completed120778 checks with zero failures, exit0 and empty stderr. It reconstructs every generated Lean source, authenticates the exact source graph, all34 native objects, complete command/resource streams, original metadata and full official runtime inventory. The original5,876,698-byte ZIP is retained with all362 members, including the exact hidden workflow control. No file supplement is allowed or used. This reader performs no Lean or artifact-code execution.

Original job-log frames/end marker are outside this artifact authentication. The historical proof source_commit:null remains unchanged; the later source-publication commit is recorded separately only after actual Git readback. This packet establishes only the original row718 triple. Whole H3/root integration, the upstream stock gate and submission remain separate scopes.

COMPLETION.json, publication-manifest.json and SHA256SUMS index the exact source/evidence packet. Preserve the original Witeg/d425/ced9 credits, f2f3 composition/adapter credit, session7a76 Row607/verifier pattern and sessiondf99 Row684/718 work.
"""
put(PREFIX+"/README.md",readme.encode())
inventory={"schema_version":1,"session_id":SESSION,"scope":SCOPE,
           "files":[{"path":p,**v} for p,v in sorted(files.items())]}
put(PREFIX+"/publication-manifest.json",encoded(inventory))
put(PREFIX+"/SHA256SUMS","".join(v["sha256"]+"  "+p+"\n" for p,v in sorted(files.items())).encode())
index={"session_id":SESSION,"scope":SCOPE,"stage_root":str(STAGE),
       "files":[{"path":p,**v} for p,v in sorted(files.items())]}
(WORK/"publication-index.json").write_bytes(encoded(index))
payload=[dict(x,base64=base64.b64encode((STAGE/x["path"]).read_bytes()).decode()) for x in index["files"]]
raw=json.dumps(payload,separators=(",",":"))
(WORK/"connector-publication-payload.json").write_text(raw)
print("DF99_ROW718_PUBLICATION_PREPARED "+json.dumps({
    "files":len(files),"source_modules":len(owned),"total_bytes":sum(x["bytes"] for x in files.values()),
    "payload_characters":len(raw),"original_artifact_retained":True,"authentication_passed":True,
    "publication_performed":False,"scope_released":False}),flush=True)
