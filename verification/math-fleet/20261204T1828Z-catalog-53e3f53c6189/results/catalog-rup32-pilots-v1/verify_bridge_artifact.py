#!/usr/bin/env python3
"""Run the pinned independent mixed-reuse reader against actual in-memory artifact bytes."""
from pathlib import Path
import argparse,hashlib,importlib.util,json
p=argparse.ArgumentParser();p.add_argument("--observation",type=Path,required=True);p.add_argument("--packet",type=Path,required=True);a=p.parse_args()
root=a.observation;packet=a.packet
reader=packet/"verify_mixed_reuse.py"
assert hashlib.sha256(reader.read_bytes()).hexdigest()=="00690347f1392cf479d2a7fda6a7b6726f3cf8b47ef60814100d761604bedb21"
spec=importlib.util.spec_from_file_location("mixed_reuse_reader",reader)
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
raw,receipt,finalizer=module.recover((root/"job.log").read_bytes())
assert raw==(root/"recovered/research-helper-receipt.json").read_bytes()
request,profile,static=module.frozen_packet(packet,(packet/"MANIFEST.json").read_bytes(),(packet/"helper-request.json").read_bytes())
run=module.json_load((root/"run.json").read_bytes());job=module.json_load((root/"job.json").read_bytes());identity=module.json_load((root/"identity.json").read_bytes())
module.metadata(run,job,identity,profile,run["head_sha"])
prior,table,rows=module.inherited_references(packet,request)
gates=module.assess_receipt(receipt,request,profile,run,job,run["head_sha"],finalizer,rows)
artifact=module.verify_artifact_bytes(ARCHIVE_BYTES,module.json_load((root/"artifacts.json").read_bytes()),raw,receipt,request,profile,run,job,packet,static,prior,table,rows)
module.save_exact(root/"artifact-integrity.json",(json.dumps(artifact,indent=2)+"\n").encode())
passed=all(gates.values()) and artifact["integrity_passed"] and artifact["all_acceptance_gates_passed"]
result={"kind":"actual_mixed_reuse_reader_execution","reader_source_sha256":module.sha(reader.read_bytes()),"wrapper_source_sha256":module.sha(Path(__file__).read_bytes()),
"run_id":run["id"],"job_id":job["id"],"commit":run["head_sha"],"request_sha256":module.sha((packet/"helper-request.json").read_bytes()),
"packet_manifest_sha256":module.sha((packet/"MANIFEST.json").read_bytes()),"raw_receipt_bytes":len(raw),"raw_receipt_sha256":module.sha(raw),
"receipt_readback_passed":all(gates.values()),"receipt_gates":gates,"failed_receipt_gates":[k for k,v in gates.items() if not v],
"artifact_integrity_checked":True,"artifact_integrity_passed":artifact["integrity_passed"],"artifact_acceptance_gates":artifact["acceptance_gates"],
"artifact_acceptance_gates_passed":artifact["all_acceptance_gates_passed"],"failed_artifact_gates":[k for k,v in artifact["acceptance_gates"].items() if not v],
"passed":passed,"bounded_pilots_independently_verified":bool(passed and profile["scope"]=="bounded_pilots"),
"concrete_catalog_refutation_independently_verified":bool(passed and profile["scope"]=="full_refutation"),
"fresh_checker_executed_by_reader":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
module.save_exact(root/"mixed-receipt-readback.json",(json.dumps(result,indent=2)+"\n").encode())
print(json.dumps({k:v for k,v in result.items() if k not in ["receipt_gates","artifact_acceptance_gates"]},indent=2))
