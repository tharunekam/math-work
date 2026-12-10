"""Run the unchanged upstream static gate on a reproducible native-data syntax candidate."""
import argparse,hashlib,json,subprocess
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--upstream",type=Path,required=True)
parser.add_argument("--baseline",type=Path,required=True)
parser.add_argument("--helper",type=Path,required=True)
parser.add_argument("--results",type=Path,required=True)
args=parser.parse_args()
root=args.upstream.resolve()
out=args.results.resolve();out.mkdir(exist_ok=True)
expected="5c8e543698dac4a9b99ae888597bfa4a4db323d1"
assert subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()==expected
raw=args.baseline.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="75adc6b2d8c2d28429b85fd24399e247732c910dacf1b9bf474ed2077598fe15"
pid="Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2"
helper=args.helper.read_text()
helper="\n".join(line for line in helper.splitlines() if not line.startswith(("import ","#print ")))
lines=raw.decode().splitlines()
assert lines[0].startswith("import OMAReductions.")
lines.insert(1,"import Mathlib.Tactic.Eval")
candidate="\n".join(lines)+"\n"+helper+"\n\ndef Cage70.Checker.Composition.gateQuotedData : List Nat :=\n  eval% (Cage70.Checker.Composition.chunks (.deadPoint 0))\n"
path=root/"proofs"/(pid+".lean");path.parent.mkdir(exist_ok=True);path.write_text(candidate)
(out/"static-gate-candidate.lean").write_text(candidate)
command=["python3","-I","tools/lint.py","proofs/"+pid+".lean","data/catalog.json"]
done=subprocess.run(command,cwd=root,capture_output=True,text=True)
receipt={"session_id":"sess-20261210-0059-a615","scope":"Unchanged upstream static gate only. The existing complete-target candidate is not recompiled by this command. The independently kernel-checked finite composition pilot is a separate receipt.",
"upstream":expected,"command":command,"exit_status":done.returncode,"source_bytes":len(candidate.encode()),
"source_sha256":hashlib.sha256(candidate.encode()).hexdigest(),
"lint_sha256":hashlib.sha256((root/"tools/lint.py").read_bytes()).hexdigest(),
"catalog_sha256":hashlib.sha256((root/"data/catalog.json").read_bytes()).hexdigest(),
"baseline_sha256":hashlib.sha256(raw).hexdigest(),"helper_sha256":hashlib.sha256(args.helper.read_bytes()).hexdigest(),
"stdout":done.stdout,"stderr":done.stderr}
(out/"static-gate.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
assert done.returncode==0
