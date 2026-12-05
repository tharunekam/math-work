"""Run the checkout's unmodified checker and prepare batch text after acceptance."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

TARGET = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H3'
FILE = f'proofs/{TARGET}.lean'
SOURCE = '0638933836795df96b80790ffe0ac9dd3716e726e1ceacd6869ab2d61b2528de'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('checkout', type=Path)
parser.add_argument('formal', type=Path)
parser.add_argument('outputs', type=Path)
parser.add_argument('--receipt-url', required=True, help='Public accepting workflow run for the same bytes')
args = parser.parse_args()
checkout, formal, out = (p.resolve() for p in (args.checkout, args.formal, args.outputs))
out.mkdir(exist_ok=True, parents=True)

def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args], text=True).strip()

if not (checkout / FILE).is_file() or hashlib.sha256((checkout / FILE).read_bytes()).hexdigest() != SOURCE:
    raise SystemExit('The staged proof differs from the audited candidate.')
head = git(checkout, 'rev-parse', 'HEAD')
base = git(checkout, 'rev-parse', 'HEAD^')
if git(checkout, 'diff', '--name-status', base, head) != f'A\t{FILE}' or git(checkout, 'status', '--porcelain'):
    raise SystemExit('Clean validation requires exactly one newly committed proof and a clean worktree.')
pin = json.loads((checkout/'data/catalog.json').read_text())['meta']['upstreamCommit']
if git(formal, 'rev-parse', 'HEAD') != pin:
    raise SystemExit('FormalConjectures checkout has a different pin.')
env = {**os.environ, 'OMA_FC':str(formal)}
# The clean upstream worktree contains exactly the ancestor closure. Use the
# canonical source staging mechanism, including its full-copy fallback.
env.pop('OMA_FC_TEMPLATE', None)
env.pop('OMA_CHECK_GIT_SOURCE', None)
cmd = ['bash', 'tools/check.sh', FILE, str(out/'verdict.json')]
with (out/'stdout').open('wb') as log, (out/'stderr').open('wb') as err:
    rc = subprocess.run(cmd, cwd=checkout, env=env, stdout=log, stderr=err).returncode
receipt = {'command':cmd,'exit':rc,'source_sha256':SOURCE,'clean_branch':git(checkout,'branch','--show-current'),'submission_commit':head,'upstream_base':base,'formal_commit':pin,'lean':subprocess.check_output(['lean','--version'],cwd=formal,env=env,text=True).strip(),'hosted_check':args.receipt_url}
(out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
verdict=json.loads((out/'verdict.json').read_text())
if rc != 0 or verdict.get('verdict') != 'accepted' or verdict.get('target') != 'OMA.R_'+TARGET.rsplit('.',1)[0].replace('.','_')+'.H3':
    raise SystemExit('The official clean-branch verdict did not accept the exact target.')
decision_file = Path(__file__).with_name('priority-audit.json')
if decision_file.is_file():
    decision = json.loads(decision_file.read_text()).get('decision')
    if decision == 'WITHHOLD_MATHEMATICAL_OVERLAP':
        print(f'Kernel acceptance recorded for {head}; earlier mathematical implication is documented.')
        raise SystemExit(0)
context={'target':TARGET,'file':FILE,'source':SOURCE,'head':head,'base':base,'formal':pin,'url':args.receipt_url,'lean':receipt['lean'],'reason':verdict['reason']}
body = (Path(__file__).with_name('batch-body.md')).read_text()
for key,value in context.items():
    body = body.replace('<<'+key+'>>',value)
(out/'batch-body.md').write_text(body)
(out/'batch-title.txt').write_text('[batch] 1 file: '+TARGET+'\n')
print(verdict['verdict'],head,FILE)
