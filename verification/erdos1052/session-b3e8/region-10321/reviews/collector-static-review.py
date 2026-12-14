#!/usr/bin/env python3
"""Read-only source review of the optional full regional dependency collector."""
import ast
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "h3-work/regional-pruning-plan-b3e8"
LEAF = ROOT / "h3-work/runtime_review/region10321/generated/H3Region10321B3e8.lean"
OUT = Path(__file__).resolve().parent
CHECKS = []
def need(ok,label):
    if not ok: raise AssertionError(label)
    CHECKS.append(label)
def meta(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def load_module(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

collector = (SOURCE/"FullRegionalDependenciesB3e8.lean").read_bytes()
need(meta(collector)["git_blob"]=="2e2a974844192a16693ff7e73e110dc04be297fe","frozen collector")
text=collector.decode()
bindings=json.loads((SOURCE/"inputs/lean-api-bindings.json").read_bytes())
primary=[]
for x in bindings:
    b=(SOURCE/"inputs"/x["local_name"]).read_bytes()
    need(x["repository"]=="leanprover/lean4" and x["commit"]=="819816b2e0a3bf405af45ae5c7af2491d8f5bee6","exact primary Lean commit")
    need(meta(b)["git_blob"]==x["git_blob"],"primary API source "+x["path"])
    primary.append({**x,**meta(b)})
declaration=(SOURCE/"inputs/Lean_Declaration.lean").read_text()
environment=(SOURCE/"inputs/Lean_Environment.lean").read_text()
smap=(SOURCE/"inputs/Lean_Data_SMap.lean").read_text()
ranges=(SOURCE/"inputs/Lean_DeclarationRange.lean").read_text()
positions=(SOURCE/"inputs/Lean_Data_Position.lean").read_text()
need('def value? (info : ConstantInfo) (allowOpaque := false) : Option Expr' in declaration,
     "value? optional opaque flag matches actual API")
need('| .thmInfo  {value, ..}   => if allowOpaque then some value else none' in declaration and
     '| .opaqueInfo {value, ..} => if allowOpaque then some value else none' in declaration,
     "theorem and opaque expressions available")
need("structure RecursorRule where" in declaration and "rhs : Expr" in declaration and
     "rules : List RecursorRule" in declaration, "recursor rule RHS API")
need("all : List Name" in declaration and "ctors : List Name" in declaration and
     "induct  : Name" in declaration, "inductive constructor metadata API")
need("def EnvironmentHeader.moduleNames (header : EnvironmentHeader) : Array Name" in environment and
     "def getModuleIdxFor? (env : Environment) (declName : Name) : Option ModuleIdx" in environment,
     "defining module resolution API")
need("checked             : Task Kernel.Environment" in environment and
     "constants   : ConstMap" in environment, "checked complete kernel constant environment")
need("instance [Monad m] : ForIn m (SMap α β) (α × β)" in smap,
     "constant map complete iteration API")
need("def findDeclarationRanges?" in ranges and
     "deriving Inhabited, DecidableEq, Repr, ToJson, FromJson" in positions,
     "optional source range and position serialization API")
required = [
    'import all Region10321ContractB3e8',
    'let typeRefs := uniqueNames info.type.getUsedConstants',
    'info.value? (allowOpaque := true)',
    'structuralRefs := value.all.toArray ++ value.ctors.toArray',
    'structuralRefs := #[value.induct]',
    'structuralRefs := value.all.toArray',
    'structuralRefs := structuralRefs.push rule.ctor',
    'structuralRefs := structuralRefs ++ rule.rhs.getUsedConstants',
    '| .defnInfo value => sourceGroups := value.all.toArray',
    '| .thmInfo value => sourceGroups := value.all.toArray',
    '| .opaqueInfo value => sourceGroups := value.all.toArray',
    'for (name, _) in checked.constants do',
    'let seeds := uniqueNames (namedRoots ++ sourceNames)',
    'closure checked seeds.toList true',
    'closure checked publicationRoots.toList false',
    'closure checked namedRoots.toList false',
    'for name in sortedNames collected do',
    '("nodes", Json.arr edges)',
    '("type_dependencies", namesJson refs.typeRefs)',
    '("value_dependencies", namesJson refs.valueRefs)',
    '("kernel_structural_dependencies", namesJson refs.structuralRefs)',
    '("source_mutual_group_dependencies", namesJson refs.sourceGroups)',
    'env.header.trustLevel != 0',
    'throwError "the full dependency traversal encountered missing declarations"',
    'seenDisplayNames.contains displayName',
    '("name_components", Json.arr (nameComponents name))'
]
for x in required: need(x in text,"collector retains "+x)
closure=text.split("partial def closure ",1)[1].split("def namesJson",1)[0]
need(not any(w in closure for w in ["startsWith","sourceModules","relevant","namespace"]),
     "no namespace/source filter in recursion")
need("env.find? name" in closure and "(missing.insert name)" in closure,"fail-closed missing declaration tracking")
source_review=json.loads((ROOT/"h3-work/region10321-independent-b3e8/source-review.json").read_bytes())
declared=set()
for x in source_review["components"]:
    declared.update(x["scope_inventory"]["source_declaration_names"])
declared.add("E1052SessionB3e8.Region10321.registered")
declared.add("E1052SessionB3e8.Region10321Guard.exact_registered_contract")
root_text=text.split("def publicationRoots",1)[1].split("def sourceModules",1)[0]
roots=re.findall(chr(96)+r"([A-Za-z0-9_.]+)",root_text)
need(len(roots)==29 and len(set(roots))==29,"exact unique publication and retention roots")
for root in roots: need(root in declared,"bound source declaration exists "+root)
validator_source=(SOURCE/"validate_full_graph.py").read_bytes()
fixture_source=(SOURCE/"check_graph_validator.py").read_bytes()
ast.parse(validator_source);ast.parse(fixture_source)
need(True,"validator and synthetic fixture Python syntax")
testdir=OUT/"synthetic-validator-only";testdir.mkdir(exist_ok=True)
(testdir/"validate_full_graph.py").write_bytes(validator_source)
(testdir/"check_graph_validator.py").write_bytes(fixture_source)
p=subprocess.run([sys.executable,str(testdir/"check_graph_validator.py")],capture_output=True,timeout=60)
(OUT/"validator-test.stdout").write_bytes(p.stdout);(OUT/"validator-test.stderr").write_bytes(p.stderr)
need(p.returncode==0,"18 actual synthetic parser/control checks exit zero")
synthetic=json.loads((testdir/"validator-negative-checks.json").read_bytes())
need(synthetic["checks_passed"]==18 and synthetic["actual_Lean_graph_read"] is False and
     synthetic["pruning_accepted"] is False,"synthetic results explicitly remain nonproof")
v=load_module(testdir/"validate_full_graph.py","regional_validator_independent")
f=load_module(testdir/"check_graph_validator.py","regional_fixture_independent")
g=f.fixture()
g["source_modules"]=["H3Region10321B3e8","ArbitraryWrongGuard"]
try: v.validate(g)
except ValueError as exc: wrong_module=str(exc)
else: raise AssertionError("wrong guard module accepted")
need("exact leaf and independent guard" in wrong_module,"exact module pair rejected independently")
report={
 "schema":"e1052-full-regional-collector-independent-source-review-v1",
 "session_id":"sess-20261214-0606-b3e8",
 "status":"OPTIONAL_POST_PROOF_SOURCE_REVIEW_PASSED_EXECUTION_PENDING",
 "collector":meta(collector),"validator":meta(validator_source),"synthetic_driver":meta(fixture_source),
 "leaf":meta(LEAF.read_bytes()),"guard_git_blob":"e781d453c62f2c1045dae6743ca462c901329ce1",
 "primary_api_bindings":primary,"roots":roots,"checks_passed":len(CHECKS),
 "actual_Lean_execution":False,"actual_graph_read":False,"pruned_source_created":False,
 "pruning_accepted":False,"stock_verdict":None,
 "synthetic_validation":{"argv":[sys.executable,str(testdir/"check_graph_validator.py")],
                         "exit_code":p.returncode,"stdout":meta(p.stdout),"stderr":meta(p.stderr),
                         "report":synthetic,"wrong_guard_module_rejected":wrong_module},
 "source_assessment":[
  "Every constant originating in the exact leaf and guard modules is an extra collection seed.",
  "All reachable nodes and direct edges are exported; no namespace filter appears in traversal.",
  "Kernel closure includes types, definition/theorem/opaque values, inductive/constructor metadata and recursor rule RHS.",
  "Mutual source declaration groups are exported separately and affect the conservative source closure.",
  "Exact Name components plus display-name collision rejection avoid silently conflating names.",
  "Missing constants or a nonzero recorded trust level fail the collector.",
  "Source ranges may be null; compiled graph permission is never source-span or tactic-reference permission.",
  "The validator independently recomputes full, publication and retained-root closures and never grants a pruning verdict."
 ],
 "required_isolation":[
  "Run only after fresh whole-leaf and independent-guard strict compile plus kernel acceptance.",
  "Record collector command, actual exit, raw streams, graph hash and imported object/source hashes separately.",
  "Collector failure must not change a proved leaf into a failed proof, and must never masquerade as a successful graph.",
  "Optional collection must not weaken, skip or reorder the existing proof gates.",
  "No claim of Lean syntax acceptance, actual complete graph or safe pruning follows from this static review."
 ],
 "remaining_actual_risks":[
  "Collector source has not been Lean-compiled; field/API source review does not replace its real invocation.",
  "Whole-environment module lookup and full closure may be expensive; actual bounded execution is required.",
  "A later pruning transform still requires lexical references, source-span ownership, reversibility, recompilation and the exact regional contract."
 ]
}
(OUT/"collector-source-review.json").write_bytes((json.dumps(report,sort_keys=True,ensure_ascii=False,indent=2)+"\n").encode())
print(json.dumps({"status":report["status"],"checks_passed":len(CHECKS),"synthetic_checks":18,
                  "collector":meta(collector),"validator":meta(validator_source),
                  "actual_Lean_execution":False,"pruning_accepted":False},sort_keys=True))
