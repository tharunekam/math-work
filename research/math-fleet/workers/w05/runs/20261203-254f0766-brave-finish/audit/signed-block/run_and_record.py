"""Run one locked kernel check and bind its result to the precise source bytes."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

here=Path(__file__).resolve().parent
root=here.parent.parent
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
source=here/'SignedBlocks.lean'
before=digest(source)
started=utc(); start=time.monotonic()
p=subprocess.run(['bash',str(here/'check.sh')],capture_output=True)
output=p.stdout+p.stderr
if before!=digest(source):
    raise RuntimeError('Source changed while verification was running')
(here/'kernel.log').write_bytes(output)
reports={name:[x.strip() for x in values.split(',') if x.strip()]
         for name,values in re.findall(r"'(OMA\.CoinSignedBlocks489584\.[^']+)' depends on axioms: \[([^\]]*)\]",output.decode())}
for name in re.findall(r"'(OMA\.CoinSignedBlocks489584\.[^']+)' does not depend on any axioms",output.decode()):
    reports[name]=[]
expected={'OMA.CoinSignedBlocks489584.encode_block','OMA.CoinSignedBlocks489584.encode_below'}
ok=p.returncode==0 and reports.keys()==expected and all(set(r)<= {'propext','Classical.choice','Quot.sound'} for r in reports.values())
record={'status':'kernel-checked auxiliary coding result' if ok else 'unverified','startedUTC':started,'finishedUTC':utc(),'elapsedSecondsIncludingLockWait':round(time.monotonic()-start,3),'exitCode':p.returncode,'source':source.name,'sourceSHA256':before,'fixtureSHA256':digest(root/'coin/resume-root/signed-block-11-3.json'),'logSHA256':digest(here/'kernel.log'),'axiomsByTheorem':reports,'mathlib':subprocess.check_output(['git','-C',str(root/'lean-runtime/formal-conjectures/.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip(),'lean':json.loads((root/'lean-runtime/setup-receipt.json').read_text())['lean'],'command':'bash publication-audit/signed-block/check.sh','rootSolved':False,'officialRootCheckerRun':False,'scope':'All 2048 modular residues and induction for arbitrary numbers of full blocks; arbitrary partial-word alignment and the consequence for coin masks are discussed separately on paper.'}
name='verification.json' if ok else 'failed-check.json'
(here/name).write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'exit':p.returncode,'sha256':before,'reports':reports}))
sys.exit(0 if ok else 1)
