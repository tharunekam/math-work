#!/usr/bin/env python3
"""Run the pinned independent sharded reader against an in-memory artifact."""
import argparse,hashlib,importlib.util,io,json,shutil,sys
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("--observation",required=True)
p.add_argument("--packet",required=True)
a=p.parse_args()
root=Path(a.observation);packet=Path(a.packet)
source=packet/"sharded_catalog_reader.py"
if hashlib.sha256(source.read_bytes()).hexdigest()!="1bddd8dbc6d5167450c5122e69940e31988936767747bab80c9bf1ecb98261f0":
    raise ValueError("Pinned sharded reader differs")
spec=importlib.util.spec_from_file_location("independent_sharded_reader",source)
reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
output=root/"sharded-recovered"
argv=["sharded_catalog_reader.py","--logs",str(root/"job.log"),"--packet",str(packet),
      "--packet-manifest",str(packet/"MANIFEST.json"),"--run",str(root/"run.json"),
      "--job",str(root/"job.json"),"--identity",str(root/"identity.json"),
      "--commit","aa613ffbd9ef33b0ab94d2bd4fc0bbf2bb11e9e3","--output",str(output),
      "--artifacts",str(root/"artifacts.json"),"--zip","-"]
previous_argv,previous_stdin=sys.argv,sys.stdin
stream=io.TextIOWrapper(io.BytesIO(ARCHIVE_BYTES))
try:
    sys.argv=argv;sys.stdin=stream
    reader_exit=reader.main()
finally:
    sys.argv=previous_argv;sys.stdin=previous_stdin
    stream.close()
readback=json.loads((output/"receipt-readback.json").read_text())
shutil.copyfile(output/"receipt-readback.json",root/"sharded-receipt-readback.json")
raw=(output/"research-helper-receipt.json").read_bytes()
if raw!=(root/"recovered/research-helper-receipt.json").read_bytes():
    raise ValueError("Independent raw receipts differ")
if not readback.get("artifact_integrity_checked"):
    raise ValueError("Independent artifact validation did not complete: "+str(readback.get("validation_error")))
shutil.copyfile(output/"artifact-integrity.json",root/"artifact-integrity.json")
print(json.dumps({"reader_exit":reader_exit,"passed":readback["passed"],
    "receipt_readback_passed":readback["receipt_readback_passed"],
    "artifact_integrity_passed":readback["artifact_integrity_passed"],
    "artifact_acceptance_gates_passed":readback["artifact_acceptance_gates_passed"]}))
