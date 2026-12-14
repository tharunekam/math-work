#!/usr/bin/env python3
"""Authenticate the import-only collector repair and both rejected tiny fixtures."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
BASE=ROOT/"h3-work/regional-pruning-plan-b3e8"
OUT=Path(__file__).resolve().parent
def meta(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
new=(BASE/"FullRegionalDependenciesB3e8.lean").read_bytes()
assert meta(new)["git_blob"]=="b628ff1623afa04423f30f7127146dfc520eeced"
before=b"import Lean\nimport all Region10321ContractB3e8\n"
after=b"import Lean\nimport Region10321ContractB3e8\n"
assert new.startswith(after)
old=before+new[len(after):]
assert meta(old)["git_blob"]=="2e2a974844192a16693ff7e73e110dc04be297fe"
assert len(old)-len(new)==4
primary=(BASE/"inputs/Lean_Environment.lean").read_bytes()
assert meta(primary)["git_blob"]=="33928512dadcfa2e42a307499e9228596da0341a"
tick=bytes([96])
assert b"in a non-"+tick+b"module"+tick+b" file, this is identical to "+tick+b"modules"+tick in primary
attempts=[]
for name,expected_count in [("attempt-01",8),("attempt-02",1)]:
 folder=BASE/"metadata-fixture"/name
 raw=(folder/"commands.json").read_bytes();rows=json.loads(raw)
 assert len(rows)==expected_count
 streams=[]
 for row in rows:
  for field in ["stdout","stderr","resources"]:
   r=row[field];path=folder/r["path"];b=path.read_bytes()
   assert len(b)==r["bytes"] and hashlib.sha256(b).hexdigest()==r["sha256"]
   streams.append({"path":str(path.relative_to(ROOT)),**meta(b)})
 assert rows[-1]["label"]=="collect-full-fixture-graph" and rows[-1]["exit_code"]==1
 assert rows[-1]["status"]=="failed" and rows[-1]["timeout_seconds"]==45
 assert rows[-1]["argv"]==["lean","--trust=0","-M3500","-j1","-DElab.async=false","-DwarningAsError=true","--json","FixtureCollectorB3e8.lean"]
 result=json.loads((folder/"result.json").read_bytes())
 assert result["status"]=="METADATA_FIXTURE_FAILED_ONLY"
 assert all(result[x] is False for x in ["full_H3_proof","pruning_accepted","real_leaf_compiled","real_leaf_graph_accepted"])
 errors=[json.loads(l) for l in (folder/rows[-1]["stdout"]["path"]).read_text().splitlines()]
 assert len(errors)==1 and errors[0]["severity"]=="error"
 if name=="attempt-01":
  assert errors[0]["pos"]["line"]==2 and "cannot use" in errors[0]["data"] and "import all" in errors[0]["data"]
  assert [r["exit_code"] for r in rows]==[0,0,0,0,0,0,0,1]
 else:
  assert errors[0]["pos"]["line"]==1 and "Lean.olean.private" in errors[0]["data"] and "No such file or directory" in errors[0]["data"]
 assert not (folder/"fixture-full-graph.json").exists()
 attempts.append({"attempt":name,"commands":meta(raw),"command_count":len(rows),"streams":streams,
                  "actual_collector_exit":1,"actual_error":errors[0],
                  "result":meta((folder/"result.json").read_bytes()),
                  "fixture_source":meta((folder/"project/FixtureCollectorB3e8.lean").read_bytes())})
fixture1=(BASE/"metadata-fixture/attempt-01/project/FixtureCollectorB3e8.lean").read_bytes()
fixture2=(BASE/"metadata-fixture/attempt-02/project/FixtureCollectorB3e8.lean").read_bytes()
assert fixture1.replace(b"import all FixtureGuardB3e8\n",b"import FixtureGuardB3e8\n",1)==fixture2
report={
 "schema":"e1052-full-regional-collector-import-repair-review-v1",
 "session_id":"sess-20261214-0606-b3e8",
 "status":"IMPORT_ONLY_REPAIR_SOURCE_REVIEW_PASSED_REAL_GRAPH_PENDING",
 "supersedes_collector_git_blob":meta(old)["git_blob"],"corrected_collector":meta(new),
 "prior_source_review_git_blob":"cc4ffd8e3fcbf200823e6b4b031bbbb4581ec821",
 "prior_validator_git_blob":"2a070cbc85965865600f0fbaceb05397659cc752",
 "exact_delta":{"old":before.decode(),"new":after.decode(),"bytes_removed":4,"all_other_body_bytes_identical":True},
 "primary_API":meta(primary),"primary_commit":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
 "import_reason":"The collector is a classic non-module Lean file. The pinned EnvironmentHeader documents that classic imports load all modules; its import-all syntax requires a module declaration and failed before graph execution.",
 "actual_fixture_attempts":attempts,"commands_authenticated":9,"raw_streams_authenticated":27,
 "actual_graph_accepted":False,"actual_collector_API_acceptance":False,
 "actual_fixture_import_syntax_failure_preserved":True,
 "corrected_fixture_limit":"The corrected tiny fixture stopped loading omitted local Lean.olean.private before collector elaboration. This is not successful API or graph validation.",
 "new_Lean_execution_by_reviewer":False,"regional_leaf_recompiled":False,
 "production_proof_or_type_changed":False,"ref_mutation":False,
 "pruning_accepted":False,"full_H3_proof":False,"stock_verdict":None,
 "hosted_requirement":"Keep corrected collection optional and after actual whole-leaf/guard acceptance. The hosted full archive supplies its own Lean metadata, but actual success still must be observed."
}
(OUT/"collector-import-repair-review.json").write_bytes((json.dumps(report,sort_keys=True,ensure_ascii=False,indent=2)+"\n").encode())
print(json.dumps({"status":report["status"],"corrected_collector":meta(new),"commands":9,"streams":27,"actual_graph_accepted":False}))
