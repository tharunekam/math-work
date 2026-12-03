#!/usr/bin/env python3
"""Read-only validation of one already downloaded native receipt; never invokes Lean."""
from pathlib import Path,PurePosixPath
from hashlib import sha256,sha1
from datetime import datetime
import json,re,stat,zipfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
OUT=BASE/"artifact"
ROOT=BASE.parents[1]
RUN=46409463567
JOB=141816266365
ARTIFACT=15377815483
REQUEST="8c4756b192fb9632ec9657a249bdf158d7caedd7"
SOURCE="b91192d2a0f46937d7fd362c64c38182b3ade1ad"
TARGET="Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1"
PROOF_PATH="proofs/"+TARGET+".lean"
TYPE="OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1"
IMPORT="OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47"
OWNER="tharunekam/open-math-agents"
WPATH=".github/workflows/math-fleet-w07-erdos1052-replay-verify.yml"
DPATH="research/math-fleet/workers/w07/verify_erdos1052_replay.py"
PIN={
 "checker_repository":OWNER,"checker_commit":"e191f84ed55c2358d609a1160837cbc1397e06bd",
 "formal_conjectures_repository":"google-deepmind/formal-conjectures",
 "formal_conjectures_commit":"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
 "mathlib_commit":"0df444a360eaa60ab8c11dca51a86af692955474",
 "lean_toolchain":"leanprover/lean4:v4.33.1",
}
def digest(b):return sha256(b).hexdigest()
def blob(b):return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def pairs(xs):
 d={}
 for k,v in xs:
  assert k not in d
  d[k]=v
 return d
def read(path):return json.loads(path.read_text(),object_pairs_hook=pairs)
def j(name):return read(OUT/name)
def zero(d):assert type(d["exit_code"]) is int and d["exit_code"]==0

metadata=read(BASE/"ACTUAL_RUN_METADATA.json")
assert metadata["repository"]==OWNER
assert metadata["run"]["id"]==RUN and metadata["run"]["head_sha"]==REQUEST
assert metadata["run"]["event"]=="push" and metadata["run"]["run_attempt"]==1
assert metadata["run"]["status"]=="completed" and metadata["run"]["conclusion"]=="success"
assert metadata["run"]["path"]==WPATH
assert metadata["job"]["id"]==JOB and metadata["job"]["run_id"]==RUN
assert metadata["job"]["status"]=="completed" and metadata["job"]["conclusion"]=="success"
assert len(metadata["job"]["steps"])==22
assert all(s["status"]=="completed" and s["conclusion"]=="success" for s in metadata["job"]["steps"])
a=metadata["artifact"]
assert a["id"]==ARTIFACT and a["workflow_run"]["id"]==RUN
assert a["workflow_run"]["head_sha"]==REQUEST
assert a["workflow_run"]["head_branch"]=="research/math-fleet/w07" and a["expired"] is False
archive=BASE/"actual-artifact.zip"; raw=archive.read_bytes()
assert len(raw)==a["size_in_bytes"]==28850
assert digest(raw)=="e835960c05b9bfe43bfcbe5def1c9740b9af5c5e85f1c40bcf06e794c0f804c0"
assert a["digest"]=="sha256:"+digest(raw)
with zipfile.ZipFile(archive) as z:
 names=z.namelist()
 assert len(names)==len(set(names))==27
 for info in z.infolist():
  path=PurePosixPath(info.filename)
  assert not path.is_absolute() and ".." not in path.parts and "\\" not in info.filename
  assert not info.is_dir() and not stat.S_ISLNK(info.external_attr>>16)
  local=OUT.joinpath(*path.parts)
  assert local.is_file() and not local.is_symlink()
  data=z.read(info.filename)
  data.decode("utf-8")
  assert local.read_bytes()==data
assert set(names)=={str(p.relative_to(OUT)) for p in OUT.rglob("*") if p.is_file()}
checks={}
for line in (OUT/"SHA256SUMS").read_text().splitlines():
 h,path=line.split("  ",1)
 assert path not in checks and re.fullmatch("[0-9a-f]{64}",h)
 checks[path]=h
 assert digest((OUT/path).read_bytes())==h
assert len(checks)==26 and set(checks)==set(names)-{"SHA256SUMS"}

request=j("request.json")
expected={**PIN,"schema_version":1,"request_id":"w07-erdos1052-replay-publication-"+REQUEST,
 "purpose":"proof_verification","target_id":TARGET,"source_repository":OWNER,
 "source_commit":SOURCE,"proof_path":PROOF_PATH,
 "proof_git_blob":"a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea",
 "proof_sha256":"ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a"}
assert request==expected
fields={k:request[k] for k in (*PIN,"proof_path","proof_sha256")}
key=digest(json.dumps(fields,sort_keys=True,separators=(",",":")).encode())
assert key=="1ed89aae2f74b8c765c83370e0bbd07a95214b64f54ff383a5139abc181d9dff"
v=j("validation.json");provenance=j("provenance.json")
assert v["status"]=="validated" and v["request_sha256"]==digest((OUT/"request.json").read_bytes())
assert v["verification_key"]==key and set(v["changed_paths"])=={WPATH,DPATH}
assert v["parent_reduction_git_blob"]=="39c3b79102e2499a996e5e54c6b69e6782e95088"
assert provenance["request"]==request and provenance["workflow_commit"]==REQUEST
assert provenance["run_id"]==str(RUN) and provenance["run_attempt"]=="1"
assert provenance["run_url"]==metadata["run"]["html_url"] and provenance["verification_key"]==key
assert provenance["upstream_acceptance_observed"] is False
pub=ROOT/"w07-continuation/publication-runtime"
direct=read(HERE/"TRIAGE_REQUEST_COMMIT_READBACK.json")
assert direct["sha"]==REQUEST and direct["parents"]==["3cf1f08e444c2da2be9bbc6d61d7cdc12556ee95"]
assert len(direct["files"])==2 and {f["path"] for f in direct["files"]}=={DPATH,WPATH}
for path,pin,field in [
 (DPATH,"a04e2da603e3c00ef2b2f126c2d9a849f86eff03a029aa90e675d43e84518043","helper_driver_sha256"),
 (WPATH,"0a5a9334fc9323444cf6fc535016564bfb41a8697f31a224f90c9ee7093c29f6","helper_workflow_sha256")]:
 b=(pub/path).read_bytes()
 assert digest(b)==pin==v[field]
 assert next(f for f in direct["files"] if f["path"]==path)["git_blob"]==blob(b)
clean=read(pub/"independent_review/TRIAGE_CLEAN_SOURCE_READBACK.json")
assert clean["sha"]==SOURCE and clean["parents"]==["86dc546371dc9a41ca4c4f7bc791dcef991ba2d9"]
assert len(clean["files"])==1 and clean["files"][0]["sha"]==request["proof_git_blob"]

proof=(OUT/"source.lean").read_bytes()
guard=("example : _root_."+TYPE+" := _root_.OMA.solution\n").encode()
suffix=b"\n"+guard+b"#print axioms OMA.solution\n"
compiled=(OUT/"compiled-submission.lean").read_bytes()
assert len(proof)==8176 and blob(proof)==request["proof_git_blob"] and digest(proof)==request["proof_sha256"]
assert (OUT/"guard.lean").read_bytes()==guard and len(guard)==98
assert compiled==proof+suffix and len(compiled)==8302
compiled_hash=digest(compiled)
assert compiled_hash=="3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d"
assert digest(suffix)=="9ca89bd19fa861f0c5866d27927d511f75c77b343f008a08793f96d044c963a8"
old=ROOT/"w03-helper-review/w07-replay-native-46390774112"
prior_bytes=(old/"TRIAGE_ACTUAL_REPLAY_RECEIPT_REVIEW.json").read_bytes()
assert digest(prior_bytes)=="36a5b35d02050faefadc7fddc9ac203608d4f63e7b22e123f4fd8a2190207ad4"
prior=json.loads(prior_bytes)
old_env_bytes=(old/"artifact/environment.json").read_bytes()
assert digest(old_env_bytes)==prior["pins"]["environment_sha256"]
old_env=json.loads(old_env_bytes)
env=j("environment.json");helper_env=j("helper-environment.json")
assert len(env["packages"])==9 and env["packages"]==old_env["packages"]
assert env["versions"]["lean"]==prior["pins"]["lean_version"]
assert env["versions"]["lake"]==old_env["versions"]["lake"]
assert env["elan_bootstrap_commit"]==old_env["elan_bootstrap_commit"]=="3cc76985a1becb3c03cd65c1c5007e6f186ae474"
assert digest((OUT/"elan-init.sh").read_bytes())=="a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53"
manifest_pin="c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
assert helper_env["status"]=="validated" and helper_env["environment_sha256"]==digest((OUT/"environment.json").read_bytes())
assert helper_env["fc_manifest_sha256"]==provenance["fc_manifest_sha256"]==manifest_pin
assert provenance["checker_sha256"]==prior["pins"]["checker_files_sha256"]
assert provenance["catalog_sha256"]=="ecb4877fc0a9c2e52f39d7cc76260a4a6370ce9fb2335839422d1422086a357f"
assert provenance["verifier_files_sha256"]["research/math-fleet/verifier/verify.py"]=="dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c"
assert provenance["verifier_files_sha256"]["research/math-fleet/verifier/lake-log.py"]==digest((OUT/"bin/lake").read_bytes())=="5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac"
assert proof==(old/"artifact/source.lean").read_bytes()
assert compiled==(old/"artifact/compiled-submission.lean").read_bytes()
assert guard==(old/"artifact/guard.lean").read_bytes()

lint=j("lint.json");verdict=j("verdict.json");official=j("result.json");helper=j("helper-result.json")
assert lint["ok"] is True and lint["errors"]==[]
assert (lint["type"],lint["polarity"],lint["target"],lint["theorem"],lint["imports"])==("step","proof",TYPE,"OMA.solution",IMPORT)
assert all(verdict[k]==value for k,value in lint.items())
assert verdict["verdict"]==official["status"]==official["official_checker_verdict"]=="accepted"
assert helper["status"]=="kernel_checked" and helper["scope"]=="w07_clean_publication_head_verification"
assert helper["official_result"]==official and helper["guard_bytes_verified"] is True
assert helper["verification_key"]==key and helper["compiled_sha256"]==compiled_hash
assert helper["normal_proof_pr_created"] is False and helper["catalog_target_completed"] is False
assert helper["owner_target_lease_mutated"] is False and helper["upstream_acceptance_observed"] is False
for name in ["lint-exit.json","checker-exit.json","build-invocation.json","proof-invocation.json"]:zero(j(name))
runtime="/home/runner/work/open-math-agents/open-math-agents"
assert j("checker-exit.json")["argv"]==["bash","tools/check.sh",PROOF_PATH,runtime+"/evidence/verdict.json"]
build=j("build-invocation.json");inv=j("proof-invocation.json")
assert build["argv"]==[runtime+"/.elan/bin/lake","build",IMPORT]
assert inv["argv"][:3]==[runtime+"/.elan/bin/lake","env","lean"] and len(inv["argv"])==4
assert re.fullmatch(r"OMASubmission_[0-9]+\.lean",inv["argv"][3])
assert build["cwd"]==inv["cwd"]==runtime+"/fc"
assert build["lean_num_threads"]==inv["lean_num_threads"]==provenance["lean_num_threads"]=="1"
assert inv["compiled_sha256"]==compiled_hash
elapsed={}
for name,item in [("build",build),("proof",inv)]:
 start=datetime.fromisoformat(item["started_at"]);end=datetime.fromisoformat(item["finished_at"])
 assert start<end
 elapsed[name]=(end-start).total_seconds()
assert datetime.fromisoformat(build["finished_at"])<=datetime.fromisoformat(inv["started_at"])
assert datetime.fromisoformat(inv["finished_at"])<=datetime.fromisoformat(official["finished_at"])
log=(OUT/"proof.log").read_text()
matches=list(re.finditer(r"^'OMA\.solution' depends on axioms: \[([^\]]*)\]\r?$",log,re.M))
assert len(matches)==1 and "sorryAx" not in log
axioms=sorted(x.strip() for x in matches[0][1].split(","))
assert axioms==["Classical.choice","Quot.sound","propext"]
assert j("axioms.json")["axioms"]==helper["axioms"]==official["axioms"]==axioms
assert j("axioms.json")["actual_report"]==matches[0][0].rstrip("\r")
assert "Build completed successfully" in (OUT/"build.log").read_text()
allowed={"HOME","PATH","LANG","LC_ALL","TMPDIR","ELAN_HOME","OMA_FC","GITHUB_WORKSPACE",
         "LEAN_NUM_THREADS","GIT_TERMINAL_PROMPT","GIT_CONFIG_NOSYSTEM","GIT_CONFIG_GLOBAL"}
check_env=j("helper-check-environment.json")
assert check_env["credential_environment_forwarded"] is False
assert set(check_env["forwarded_names"])<=allowed

result={
 "status":"PASS_INDEPENDENT_ACTUAL_NATIVE_RECEIPT",
 "repository":OWNER,"run_id":RUN,"job_id":JOB,"artifact_id":ARTIFACT,
 "request_commit":REQUEST,"source_commit":SOURCE,"verification_key":key,
 "new_source_head_bound_separately_from_verification_key":True,
 "zip_bytes":len(raw),"zip_sha256":digest(raw),"zip_members_exactly_match_extraction":True,
 "artifact_files":len(names),"checksum_entries":len(checks),
 "source_sha256":digest(proof),"source_git_blob":blob(proof),"source_bytes":len(proof),
 "compiled_sha256":compiled_hash,"compiled_bytes":len(compiled),
 "guard_sha256":digest(guard),"guard_bytes":len(guard),"guard_suffix_sha256":digest(suffix),
 "proof_compiled_guard_byte_equal_to_prior_accepted_source":True,
 "actual_package_revisions":env["packages"],"actual_versions":env["versions"],
 "prior_elan_version":old_env["versions"]["elan"],
 "elan_release_changed_but_not_a_contract_violation":True,
 "full_dependency_manifest_sha256":manifest_pin,
 "strict_integer_zero_exits":["lint","checker","build","proof"],
 "elapsed_seconds":elapsed,"axioms":axioms,
 "native_warning":"Only the unnecessarySeqFocus linter warning in the proof log.",
 "all22_job_steps_success":True,
 "pre_proof_environment_only":True,
 "prebuilt_origin_attestation_limitation_preserved":True,
 "independent_request_commit_readback_verified":True,
 "actual_source_and_request_records":True,
 "artifact_inventory":[{"path":name,"bytes":(OUT/name).stat().st_size,"sha256":digest((OUT/name).read_bytes())} for name in sorted(names)],
 "reviewer_native_runs":0,"reviewer_artifact_downloads":0,"remote_mutations":False
}
target=HERE/"TRIAGE_NATIVE_RECEIPT_CHECK_RESULT.json"
with target.open("x") as f:f.write(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"run_id":RUN,"source_commit":SOURCE,
                  "zip_sha256":result["zip_sha256"],"axioms":axioms,
                  "elapsed_seconds":elapsed,"result_sha256":digest(target.read_bytes())}))
