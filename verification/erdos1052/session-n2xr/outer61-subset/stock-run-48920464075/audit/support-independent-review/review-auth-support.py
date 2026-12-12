#!/usr/bin/env python3
"""Independently review the frozen transport/diagnostic support before artifact arrival."""
from pathlib import Path
import ast
import copy
import datetime
import hashlib
import importlib.util
import json
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORK = HERE.parents[2]
PACKET = WORK/"math-work/verification/erdos1052/session-n2xr/outer61-subset/initial-stock-audit"
PRE = HERE.parent/"outer61-independent-review"
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def need(ok,why):
    if not ok: raise ValueError(why)
raw_index=(PACKET/"AUDIT_SHA256SUMS.json").read_bytes()
need(sha(raw_index)=="8743b9ded256f7ffdae0e79d3ca8625c0b07279f61f6603ce1ed65ebf5018eb6","frozen support index")
index=json.loads(raw_index)
need(len(index)==15 and len({x["path"] for x in index})==15,"support index cardinality")
for row in index:
    data=(PACKET/row["path"]).read_bytes()
    need(len(data)==row["bytes"] and sha(data)==row["sha256"] and blob(data)==row["git_blob"],"indexed support bytes "+row["path"])
pins=json.loads((PACKET/"pins.json").read_bytes())
manifest=json.loads((PACKET/"expected-manifest.json").read_bytes())
pre=json.loads((PRE/"independent-review.json").read_text())
need(pins["source"]["sha256"]==pre["source"]["sha256"] and pins["manifest"]["sha256"]==pre["manifest"]["sha256"],"independent source/manifest pins")
need((PACKET/"expected-manifest.json").read_bytes()==(PRE/"proposed-manifest.json").read_bytes(),"frozen manifest literal bytes")
need(pins["upstream_base"]==pre["canonical_base"] and pins["expected_import_git_blob"]==pre["canonical_prerequisite"]["git_blob"],"canonical scope")
known=json.loads((WORK/"math-work/verification/session-n2xr/stock-run-48915412494/archive/before-trusted-inputs.json").read_text())
need(known==pins["trusted_inputs"],"all six unchanged critical SHA256/Git identities match independently authenticated earlier canonical bytes")
own_canonical=json.loads((PRE/"canonical-base-readbacks.json").read_text())
canonical=json.loads((PACKET/"canonical-base-readbacks.json").read_text())
for key in ["canonical_base","commit","root_tree","tools_tree","data_tree","parent_import","exact_proof_absence"]:
    need(canonical[key]==own_canonical[key],"independent canonical readback "+key)
for key,filename in [("tools/check.sh","canonical-check.sh"),("tools/oma_guard.lean","canonical-oma_guard.lean")]:
    b=(PACKET/filename).read_bytes()
    need(sha(b)==pins["trusted_inputs"][key]["sha256"] and blob(b)==pins["trusted_inputs"][key]["git_blob"],"canonical helper "+key)
need(sha((PACKET/"parse_stock_diagnostics.py").read_bytes())=="c401f36665d36ec4d230b0b3db4f9bb42f12e884483df4711c561afa49776ddb","unchanged reviewed parser")
worker=json.loads((HERE/"immutable-worker-readbacks.json").read_text())
need(worker["worker"]=="7f59ad0ef7d5c223701d106d873b8eb8fcfacaf4" and worker["run_id"]==48920464075 and worker["job_id"]==150458113884,"actual immutable worker/run binding")
for record in worker["files"]:
    pin=pins[record["key"]]; b=record["content"].encode()
    need(record["path"]==pin["path"] and record["sha"]==pin["git_blob"],"worker file path/Git binding")
    need(len(b)==pin["bytes"] and sha(b)==pin["sha256"] and blob(b)==pin["git_blob"],"worker complete bytes "+record["key"])
    need(record["display_url"]=="https://github.com/tharunekam/math-work/blob/"+worker["worker"]+"/"+pin["path"],"worker immutable reference")
    if record["key"]=="source": source=b
need(source==(WORK/"math-work"/pins["source"]["path"]).read_bytes(),"worker/local source equality")
scripts={}
for name in ["outer61_common.py","authenticate_initial_artifact.py","review_initial.py","parse_stock_diagnostics.py"]:
    text=(PACKET/name).read_text(); tree=ast.parse(text);scripts[name]={"sha256":sha(text.encode()),"assertion_calls":sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ("require","need") for n in ast.walk(tree))}
common_text=(PACKET/"outer61_common.py").read_text()
common_ast=ast.parse(common_text)
fn=next(n for n in common_ast.body if isinstance(n,ast.FunctionDef) and n.name=="reconstruct_layout")
helper_loop=copy.deepcopy(next(n for n in fn.body if isinstance(n,ast.While)))
class NormalizeScanner(ast.NodeTransformer):
    def visit_Expr(self,node):
        if isinstance(node.value,ast.Call) and isinstance(node.value.func,ast.Attribute) and isinstance(node.value.func.value,ast.Name) and node.value.func.value.id=="imports" and node.value.func.attr=="append": return None
        return self.generic_visit(node)
    def visit_Name(self,node):
        if node.id=="match": node.id="m"
        return node
helper_loop=NormalizeScanner().visit(helper_loop)
stock=(PACKET/"canonical-check.sh").read_text()
scanner=stock.split("i, end, n = 0, 0, len(src)\n",1)[1].split('out = src[:end] + "\\n" + audit + "\\n" + src[end:]',1)[0]
stock_ast=ast.parse(scanner)
stock_loop=next(n for n in stock_ast.body if isinstance(n,ast.While))
need(ast.dump(helper_loop,include_attributes=False)==ast.dump(stock_loop,include_attributes=False),"dynamic header scanner equals pinned stock scanner after observation-only normalization")
# Use an independently simple reconstruction for this immutable flat four-import header.
src=source.decode()
lines=src.splitlines(keepends=True)
header=[]
for line in lines:
    if line.startswith("import "): header.append(line)
    else: break
need(len(header)==4 and all(re.fullmatch(r"import [A-Za-z0-9_.]+\n",line) for line in header),"frozen flat import header")
end=len("".join(header))-1
guard_source=(PACKET/"canonical-oma_guard.lean").read_text()
need(guard_source.startswith("import Lean\n"),"guard header")
guard_body=guard_source[len("import Lean\n"):]
guard_command="#oma_guard proof "+pins["theorem"]+" "+pins["expected_target"]
nonce="OMA_AUDIT_"+"0"*32
generated=src[:end]+"\n"+guard_body+"\n"+src[end:]
generated+="\n"+guard_command+"\n#print \""+nonce+"\"\n#print axioms _root_."+pins["theorem"]+"\n"
manual={"source_newlines":src.count("\n"),"source_splitlines":len(src.splitlines()),"import_count":len(header),
    "guard_insertion_after_line":src[:end].count("\n")+1,"guard_inserted_lines":guard_body.count("\n")+2,
    "expected_generated_lines":{"guard":generated.count("\n")-2,"nonce":generated.count("\n")-1,"axioms":generated.count("\n")},
    "generated_bytes":len(generated.encode()),"generated_sha256":sha(generated.encode())}
spec=importlib.util.spec_from_file_location("reviewed_outer61_common",PACKET/"outer61_common.py")
common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
common.load_pins()
layout=common.reconstruct_layout(source,guard_source.encode(),guard_command,nonce,pins["theorem"])
for key,value in manual.items():need(layout[key]==value,"independent layout "+key)
need(layout["source_line_mapping_threshold"]==131,"computed mapping threshold")
need(layout["expected_generated_lines"]=={"guard":4629,"nonce":4630,"axioms":4631},"computed current layout")
report={
    "session_id":pins["session_id"],"reviewer":"submission_review","reviewed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status":"PASS_STATIC_INITIAL_ARTIFACT_SUPPORT_REVIEW_REAL_VERDICT_PENDING",
    "audit_index_sha256":sha(raw_index),"all_indexed_support_files_verified":15,"support_scripts":scripts,
    "actual_run_id":worker["run_id"],"actual_job_id":worker["job_id"],"worker_commit":worker["worker"],"run_attempt":1,
    "immutable_worker_file_pins":{row["key"]:{k:pins[row["key"]][k] for k in ["path","bytes","sha256","git_blob"]} for row in worker["files"]},
    "canonical_base":pins["upstream_base"],"canonical_tools_tree":canonical["tools_tree"]["sha"],"canonical_data_tree":canonical["data_tree"]["sha"],
    "independent_canonical_and_trusted_input_comparison":True,
    "scanner_ast_matches_pinned_stock_after_observation_only_normalization":True,
    "independent_flat_header_reconstruction_matches_helper":True,"layout_with_placeholder_nonce":layout,
    "transport_review":{"github_artifact_digest_size_name_run_worker_bound":True,"zip_paths_regular_types_duplicates_and_index_coverage_checked":True,
        "bounds":{"zip_members":64,"expanded_bytes":128*1024*1024,"member_bytes":64*1024*1024,"free_disk_margin_bytes":2*1024*1024},
        "existing_differing_extraction_not_overwritten":True,"raw_zip_retained_on_failure":True,
        "source_manifest_receipt_commands_and_all_six_trusted_inputs_pinned":True,
        "command_order_exits_stream_hashes_and_import_fault_only_retry_checked":True},
    "result_review":{"completed_run_job_attempt_workflow_and_worker_files_checked":True,"raw_joblog_receipt_must_equal_archive":True,
        "official_accepted_exit_zero_required_before_acceptance":True,"nonce_guard_axioms_bound_to_dynamic_generated_positions":True,
        "allowed_axioms_only":["Classical.choice","Quot.sound","propext"],"warnings_preserved":True,
        "initial_synthetic_staging_distinguished_from_actual_fork":True},
    "actual_artifact_review_completed":False,"official_verdict":"PENDING","artifact_downloads_by_this_reviewer":0,"lean_or_stock_launches":0,"remote_mutations":False,
    "limits":["The actual artifact, completed run/job, raw job log, exact commands and source-bound diagnostics must still be authenticated after arrival.","The support accepts an externally supplied run binding; the actual frozen IDs above and immutable worker must be retained for this run.","The transport checker allows a portable verdict-path suffix; the second artifact review will compare the full observed stock command and working directory with this reviewed workflow.","Placeholder-nonce layout demonstrates reconstruction only and is not runtime guard evidence."]
}
(HERE/"independent-support-review.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:report[k] for k in ["status","audit_index_sha256","all_indexed_support_files_verified","actual_run_id","actual_job_id","worker_commit","scanner_ast_matches_pinned_stock_after_observation_only_normalization","layout_with_placeholder_nonce"]},indent=2))
