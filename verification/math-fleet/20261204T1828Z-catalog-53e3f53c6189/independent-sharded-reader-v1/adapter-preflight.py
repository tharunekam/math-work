import sys,tty,os,json,tempfile,pathlib,ast,importlib.util,hashlib,copy,math
from datetime import datetime,timezone,timedelta
tty.setraw(sys.stdin.fileno());n=int(sys.argv[1]);print("READY "+str(n),flush=True);data=b""
while len(data)<n:data+=os.read(sys.stdin.fileno(),min(65536,n-len(data)))
p=json.loads(data);checks={}
with tempfile.TemporaryDirectory() as d:
 root=pathlib.Path(d);packet=root/"packet";packet.mkdir()
 for name,source in p["files"].items():
  target=packet/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(source)
 (root/"mixed_reuse_reader.py").write_text(p["base"])
 path=root/"verify_sharded_rup.py";path.write_text(p["reader"]);ast.parse(p["reader"])
 spec=importlib.util.spec_from_file_location("sharded_reader",path)
 reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
 checks["python_syntax_and_pinned_independent_base_import"]=True
 import io,contextlib
 (root/"MANIFEST.json").write_text(p["manifest"])
 for name,value in (("run.json",p["run"]),("job.json",p["job"]),("identity.json",p["identity"]),("artifacts.json",{"artifacts":[]})):
  (root/name).write_text(json.dumps(value))
 (root/"job.log").write_text(p["logs"])
 raw,receipt,finalizer=reader.B.recover(p["logs"].encode())
 output=root/"review";archive=io.TextIOWrapper(io.BytesIO(b"malformed test ZIP, never accepted"))
 previous_stdin,previous_argv=sys.stdin,sys.argv
 captured=io.StringIO()
 try:
  sys.stdin=archive
  sys.argv=[str(path),"--logs",str(root/"job.log"),"--packet",str(packet),"--packet-manifest",str(root/"MANIFEST.json"),
    "--run",str(root/"run.json"),"--job",str(root/"job.json"),"--identity",str(root/"identity.json"),
    "--commit",p["commit"],"--output",str(output),"--artifacts",str(root/"artifacts.json"),"--zip","-"]
  with contextlib.redirect_stdout(captured):exitcode=reader.main()
 finally:
  sys.stdin,sys.argv=previous_stdin,previous_argv
 result=json.loads((output/"receipt-readback.json").read_bytes())
 assert exitcode==1 and result["passed"] is False and result["concrete_catalog_refutation_independently_verified"] is False
 assert result["validation_error"]=="Expected one exact workflow artifact",result
 assert (output/"research-helper-receipt.json").read_bytes()==raw
 assert hashlib.sha256(raw).hexdigest()==p["raw_receipt_sha256"]
 assert not list(root.rglob("*.zip"))
 assert json.loads(captured.getvalue())==result
 print(json.dumps({"kind":"independent_sharded_reader_in_memory_cli_negative_preflight","passed":True,
   "reader_sha256":hashlib.sha256(p["reader"].encode()).hexdigest(),
   "raw_actual_atomic_pilot_receipt_preserved":True,"raw_receipt_sha256":hashlib.sha256(raw).hexdigest(),
   "synthetic_completed_metadata_used_for_negative_control":True,
   "malformed_artifact_rejected":True,"wrong_scope_receipt_not_accepted":True,"zip_file_written":False,
   "stdin_and_argv_restored":sys.stdin is previous_stdin and sys.argv is previous_argv,
   "full_refutation_acceptance_claimed":False,"official_checked":False}),flush=True)
