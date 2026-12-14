#!/usr/bin/env python3
"""Independent source review of the regional gate, without executing its commands."""
import ast
import copy
import hashlib
import json
import re
from pathlib import Path
import yaml

ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
SOURCE=ROOT/"h3-work/runtime_review/region10321"
GATE=SOURCE/"gate"
BASELINE=ROOT/"h3-work/integrated-bpe-independent-b3e8/check.py"
CHECKS=[]
def need(ok,label):
    if not ok: raise AssertionError(label)
    CHECKS.append(label)
def meta(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def funcs(s):
    return {n.name:(n,ast.get_source_segment(s,n)) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
pins={"check.py":"c11185b5edc2069e6194f1da9ed2d0b8d7c5dec6",
      "gate-manifest.json":"92d25b76198d69fa4f542d76cd70bebc05183e55",
      "workflow.yml":"adbeecfc9796a45034dd8d5b332758757cee3d0a"}
files={}
for path,pin in pins.items():
    b=(GATE/path).read_bytes()
    need(meta(b)["git_blob"]==pin,"immutable gate "+path)
    files[path]=meta(b)
driver=(GATE/"check.py").read_bytes().decode()
baseline=BASELINE.read_bytes()
need(meta(baseline)["git_blob"]=="f67a93e2e88ee67f0c745b3298909e60f694b14d","actually accepted driver baseline")
old,new=funcs(baseline.decode()),funcs(driver)
exact=sorted(k for k in old.keys()&new.keys() if old[k][1]==new[k][1])
expected_exact={"need","sha","git_blob","record","write_json","git","host_memory","command",
                "cache","prepare","build","lean_environment","bound","save_memory_policy","module_objects"}
need(set(exact)==expected_exact,"all fifteen unchanged baseline control functions")
need(new["install"][1].replace("lean-region-10321-b3e8","lean-conditional-packing-b3e8")==old["install"][1],
     "installation changes only owned archive filename")
renamed=new["collect"][1].replace("Region10321ContractB3e8","PrunedPackingContractB3e8").replace(
    "e1052-region-10321","e1052-conditional-packing").replace("H3_REGION_10321","H3_CONDITIONAL_PACKING")
need(renamed==old["collect"][1],"accepted chunked transport unchanged except variant labels")
need(old["check"][1].split("    need(len(audits)",1)[0]==new["check"][1].split("    need(len(audits)",1)[0],
     "both actual compile/replay loops unchanged byte for byte")
manifest=json.loads((GATE/"gate-manifest.json").read_bytes())
source_transform=json.loads((SOURCE/"generated/source-transform.json").read_bytes())
source_review=json.loads((HERE/"source-review.json").read_bytes())
need(manifest["schema"]=="e1052-region-10321-gate-v1","exact gate schema")
need(len(manifest["generation_inputs"])==25 and len(manifest["package_files"])==33,"all source and control inputs")
package={}
for name,binding in manifest["package_files"].items():
    p=SOURCE/name if name.startswith("inputs/") else GATE/name
    b=p.read_bytes()
    need(meta(b)==binding,"package bytes "+name)
    package[name]=meta(b)
for name,binding in manifest["generation_inputs"].items():
    b=(SOURCE/"inputs"/name).read_bytes()
    need(meta(b)==binding and manifest["package_files"]["inputs/"+name]==binding,"double-bound generation input "+name)
need({x["path"]:x["source"] for x in source_transform["parts"]}==
     {k:v for k,v in manifest["generation_inputs"].items() if not k.startswith("canonical/")},
     "all24 inverse pins agree with event package")
need(manifest["source_budget"]=={"candidate_bytes":517874,"headroom_bytes":6414,"limit_bytes":524288},
     "exact full-file source budget")
need(manifest["compile_order"]==["H3Region10321B3e8","Region10321ContractB3e8"],"exact two proof modules")
need(manifest["row_closure_premises"]==0 and manifest["full_H3_proof"] is False and
     manifest["stock_verdict"] is None,"scope and stock status remain accurate")
need(manifest["lean_version"]=="4.33.1" and
     manifest["lean_commit"]=="819816b2e0a3bf405af45ae5c7af2491d8f5bee6" and
     manifest["lean_archive_sha256"]=="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
     "official exact Lean archive identity")
need(manifest["upstream_commit"]=="c73ac2880df97f53198524ada47b44565d33a98e" and
     manifest["formal_commit"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and
     manifest["mathlib_commit"]=="0df444a360eaa60ab8c11dca51a86af692955474","accepted exact canonical toolchain")
need(manifest["compile_and_kernel_timeout_seconds"]==1200 and
     manifest["strict_compile_flags"]==["-j1","-DElab.async=false","-DwarningAsError=true"],
     "unchanged one-thread synchronous warning/timeout controls")
workflow=yaml.safe_load((GATE/"workflow.yml").read_bytes())
event=workflow.get("on",workflow.get(True))
need(set(event)=={"push"} and event["push"]["branches"]==["swarm/problem-Erdos1052.erdos_1052"],
     "only owned swarm push triggers")
needed={manifest["workflow_path"],manifest["package_path"]+"/gate-manifest.json"}|{
    manifest["package_path"]+"/"+p for p in manifest["package_files"]}
need(set(event["push"]["paths"])==needed and len(event["push"]["paths"])==len(needed),
     "all35 exact owned paths trigger and no unrelated paths")
need(workflow["permissions"]=={"contents":"read"} and workflow["concurrency"]["cancel-in-progress"] is False,
     "workflow read-only and no concurrent cancellation")
job=workflow["jobs"]["regional-leaf"];steps=job["steps"]
need(job["runs-on"]=="ubuntu-24.04" and job["timeout-minutes"]==120 and
     job["if"]=="github.repository == 'tharunekam/math-work'","isolated bounded hosted job")
for step in steps:
    if step.get("uses","").startswith("actions/checkout@"):
        need(step["uses"]=="actions/checkout@11d5960a326750d5838078e36cf38b85af677262" and
             step["with"]["persist-credentials"] is False,"immutable checkout with no retained credentials")
    if step.get("uses","").startswith("actions/upload-artifact@"):
        need(step["uses"]=="actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02" and
             step["with"]["if-no-files-found"]=="error","immutable nonempty evidence upload")
need(steps[0]["with"]["ref"]=="$"+"{{ github.sha }}" and steps[0]["with"]["path"]=="harness",
     "exact event checkout")
modes=[s.get("run","").rsplit(" ",1)[-1] for s in steps if "run" in s]
need(modes==["source","install","cache","prepare","build","check","graph","collect"],"proof before optional graph/transport")
graph_step=next(s for s in steps if s.get("run","").endswith("check.py graph"))
collect_step=next(s for s in steps if s.get("run","").endswith("check.py collect"))
need(graph_step["continue-on-error"] is True and "if" not in graph_step,
     "graph defaults to prior success and cannot replace proof outcome")
need(collect_step["if"]=="always()" and collect_step["continue-on-error"] is True,
     "bounded transport independent of proof result")
need(steps[-1]["if"]=="always()" and steps[-1]["with"]["path"]=="result/",
     "complete graph/raw/native artifact always retained")
need(meta((GATE/"workflow.yml").read_bytes())["sha256"]==manifest["workflow_sha256"],"workflow exact manifest digest")

qualified=[]
for module in manifest["compile_order"]:
    s=(GATE/(module+".lean")).read_text()
    rows=manifest["audit_source_positions"][module]
    expected_names=source_review["expected_audit_names"][:39] if module=="H3Region10321B3e8" else source_review["expected_audit_names"][39:]
    observed=[(i,l.removeprefix("#print axioms ")) for i,l in enumerate(s.splitlines(),1) if l.startswith("#print axioms ")]
    need([(r["source_line"],r["source_token"]) for r in rows]==observed,"all exact original diagnostic positions "+module)
    need([r["name"] for r in rows]==expected_names==manifest["required_axiom_reports"][module],
         "independent namespace-qualified expected names "+module)
    need(all(r["source_column"]==0 for r in rows),"column zero bindings "+module)
    qualified.extend(expected_names)
need(len(qualified)==len(set(qualified))==40,"forty unique exact named reports")

# Run only pure contract/audit parsing functions against explicitly synthetic data.
namespace={"hashlib":hashlib,"MANIFEST":manifest}
namespace["need"]=lambda ok,msg: None if ok else (_ for _ in ()).throw(RuntimeError(msg))
exec(compile(ast.Module(body=[new["canonical_contract"][0]],type_ignores=[]),"<pure-contract-only>","exec"),namespace)
contract,h=namespace["canonical_contract"]((SOURCE/"inputs/canonical/canonical-parent.lean").read_bytes())
need(contract==(GATE/"Region10321ContractB3e8.lean").read_bytes() and h==manifest["regional_type_sha256"],
     "independent in-driver contract constructor reproduces exact guard")
class VirtualFile:
    def __init__(self,text):self.text=text
    def read_text(self,*a,**k):return self.text
    def read_bytes(self):return self.text.encode()
class VirtualDir:
    def __init__(self,m):self.m=m
    def __truediv__(self,k):return VirtualFile(self.m[k])
sources={m+".lean":(GATE/(m+".lean")).read_text() for m in manifest["compile_order"]}
audit_env={"json":json,"re":re,"Path":Path,"MANIFEST":manifest,
           "ALLOWED_AXIOMS":{"propext","Classical.choice","Quot.sound"},
           "need":namespace["need"],"MODULES":VirtualDir(sources)}
exec(compile(ast.Module(body=[new["check_messages"][0]],type_ignores=[]),"<synthetic-audit-only>","exec"),audit_env)
audit_cases=[]
for module in manifest["compile_order"]:
    rows=manifest["audit_source_positions"][module]
    messages=[{"severity":"information","data":"'"+r["name"]+"' does not depend on any axioms",
               "fileName":module+".lean","pos":{"line":r["source_line"],"column":0}} for r in rows]
    def run(msgs,stderr=""):
        audit_env["RESULT"]=VirtualDir({"compile-"+module+".stdout":"\n".join(json.dumps(m) for m in msgs)+"\n",
                                      "compile-"+module+".stderr":stderr})
        return audit_env["check_messages"](module)
    need([a["name"] for a in run(messages)]==[r["name"] for r in rows],"synthetic exact-position positive "+module)
    transforms={
        "wrong namespace":lambda ms:ms[0].update(data="'Wrong.name' does not depend on any axioms"),
        "wrong line":lambda ms:ms[0]["pos"].update(line=rows[0]["source_line"]+1),
        "wrong file":lambda ms:ms[0].update(fileName="Unbound.lean"),
        "warning":lambda ms:ms[0].update(severity="warning"),
        "forbidden axiom":lambda ms:ms[0].update(data="'"+rows[0]["name"]+"' depends on axioms: [sorryAx]"),
        "missing report":lambda ms:ms.pop(),
        "duplicate report":lambda ms:ms.append(copy.deepcopy(ms[0])),
    }
    for label,mutate in transforms.items():
        ms=copy.deepcopy(messages);mutate(ms)
        try:run(ms)
        except RuntimeError:audit_cases.append({"module":module,"case":label,"result":"REJECTED_SYNTHETIC"})
        else:raise AssertionError("invalid synthetic audit accepted: "+label)
        need(True,"synthetic audit rejection "+module+" "+label)
    try:run(messages,stderr="unexpected")
    except RuntimeError:audit_cases.append({"module":module,"case":"stderr","result":"REJECTED_SYNTHETIC"})
    else:raise AssertionError("nonempty stderr accepted")
    need(True,"synthetic stderr rejection "+module)

check=new["check"][1];graph=new["graph"][1]
need(check.index('shutil.copyfile(RESULT / "commands.json", RESULT / "proof-commands.json")')<
     check.index('write_json("status.json"'),"immutable proof ledger written before acceptance")
need('status["status"] == "REGION_10321_CANONICAL_LEAF_VERIFIED"' in graph and
     'sha(RESULT / "proof-commands.json") == status["commands_sha256_at_acceptance"]' in graph,
     "graph requires proved exact event and immutable accepted command snapshot")
need('bound(collector, MANIFEST["package_files"][collector.name])' in graph and
     'env["E1052_FULL_REGIONAL_GRAPH_OUTPUT"] = str(output)' in graph and
     '"--trust=0"' in graph and '], 1200, cwd=MODULES, env=env)' in graph,
     "bound collector actual trust-zero command with timeout")
need('write_json("status.json"' not in graph and 'write_json("graph-status.json"' in graph,
     "graph cannot overwrite proof verdict")
need('data["namespace_filter_applied"] is False and data["missing_constants"] == []' in graph and
     'set(node[field]) <= known' in graph,"unfiltered graph has no missing edge targets")
need('directory = RESULT / "dependencies"' in graph and 'all_full_graph_bytes_retained_in_artifact' in graph,
     "full graph archive remains independent of bounded text transport")
need('graph_failure_blocks_pruning_only' in driver and '"failure-" + sys.argv[1] + ".json"' in driver,
     "graph failures kept as separate truthful receipt")
need(manifest["package_files"]["validate_full_graph.py"]["git_blob"]=="2a070cbc85965865600f0fbaceb05397659cc752",
     "independently reviewed exact full-graph validator pinned")
need('validators["validate"](data)' in graph and
     'bound(validator, MANIFEST["package_files"][validator.name])' in graph and
     "complete_closures_independently_recomputed" in graph,
     "independent full graph closure validation actually invoked")
report={
 "schema":"e1052-region10321-independent-gate-review-v1","session_id":"sess-20261214-0606-b3e8",
 "status":"SOURCE_GATE_REVIEW_PASSED_ACTUAL_EXECUTION_PENDING",
 "files":files,"baseline":meta(baseline),"baseline_actual_run":49254246286,
 "exact_control_functions":exact,"source_package":package,"checks_passed":len(CHECKS),
 "proof_controls":{"compile_kernel_loop_byte_identical":True,"compile_and_kernel_pairs":2,
                   "named_axiom_reports":40,"timeout_seconds_each":1200,
                   "compiler_flags":["-j1","-DElab.async=false","-DwarningAsError=true","--json"],
                   "explicit_memory_M_option":None,"kernel":["leanchecker","-v","MODULE"],
                   "allowed_axioms":["Classical.choice","Quot.sound","propext"],
                   "actual_time_timeout_wrapper_unchanged":True},
 "source_review_git_blob":"0138de463cebdcbe06c36646e947516b96de20d0",
 "collector_source_review_git_blob":"cc4ffd8e3fcbf200823e6b4b031bbbb4581ec821",
 "collector_import_repair_review_git_blob":"067b4634f8f9698f96dcd9e74195ae0e9e251d43",
 "audit_names":qualified,"synthetic_audit_rejections":audit_cases,
 "synthetic_tests_are_not_Lean_receipts":True,
 "optional_graph":{"post_proof_only":True,"proof_snapshot_immutable":True,"proof_verdict_unchanged":True,
                   "source_git_blob":"b628ff1623afa04423f30f7127146dfc520eeced",
                   "validator_git_blob":"2a070cbc85965865600f0fbaceb05397659cc752",
                   "actual_collector_trust":0,"timeout_seconds":1200,
                   "complete_graph_archived":True,"pruning_verdict":None},
 "workflow":{"owned_trigger_paths":len(needed),"run_modes":modes,"job_timeout_minutes":120,
             "contents_permission":"read","exact_event_checkout":True,"always_artifact":True},
 "new_Lean_execution":False,"source_or_ref_mutation":False,"actual_graph_read":False,
 "full_H3_proof":False,"stock_verdict":None,
 "limitations":[
  "The 517874-byte whole leaf has not yet been strictly compiled/replayed as this single file.",
  "Source size is within 512KiB but inherited module-level options and diagnostics are not normalized for the stock checker.",
  "The optional graph is research metadata. No source pruning is performed or approved by its collection.",
  "The collector import-only repair preserves actual failed tiny fixtures: initial import-all syntax failure, then missing local Lean.olean.private. Its API and real graph remain unverified until hosted execution.",
  "Pure Python namespace/position fixtures validate the new audit parser without fabricating real proof evidence."
 ]
}
(HERE/"gate-review.json").write_bytes((json.dumps(report,sort_keys=True,ensure_ascii=False,indent=2)+"\n").encode())
print(json.dumps({"status":report["status"],"checks_passed":len(CHECKS),"driver":files["check.py"],
                  "unchanged_control_functions":len(exact),"synthetic_rejections":len(audit_cases),
                  "new_Lean_execution":False},sort_keys=True))
