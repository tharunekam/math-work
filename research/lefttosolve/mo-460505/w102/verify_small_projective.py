"""Verify the small-order cutoff using Lean 4.33.1 and its standard library.

Usage: python3 verify_small_projective.py --out OUTPUT_DIR [--lean LEAN_BINARY]
Run next to SmallProjectiveOrders.lean and SmallProjectiveChecks.lean.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

parser = ArgumentParser(description=__doc__)
parser.add_argument('--out', type=Path, required=True)
parser.add_argument('--lean', default='lean')
parser.add_argument('--checks-per-process', type=int, default=0,
                    help='Split the 568 independent finite checks to cap peak memory.')
args = parser.parse_args()
src = Path(__file__).resolve().parent
out = args.out.resolve()
stage = out/'stage'
stage.mkdir(parents=True, exist_ok=True)
lean = shutil.which(args.lean) or args.lean
git_hash = subprocess.check_output([lean,'--githash'], text=True).strip()
assert git_hash == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6', git_hash
version = subprocess.check_output([lean,'--version'], text=True).strip()
env = dict(os.environ)
env['LEAN_PATH'] = str(stage) + (os.pathsep+env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
mods = ['SmallProjectiveOrders','SmallProjectiveChecks']
hashes = {}
for mod in mods:
    raw = (src/(mod+'.lean')).read_bytes()
    hashes[mod] = sha256(raw).hexdigest()
    (stage/(mod+'.lean')).write_bytes(raw)
defs = (stage/'SmallProjectiveOrders.lean').read_text()
checks = (stage/'SmallProjectiveChecks.lean').read_text()

# Establish that the proved finite intervals cover each intended input precisely.
tables = []
for width, lo in re.findall(r'theorem successorTable\d+ : \(List.range (\d+)\).all \(fun j => exactSuccessors \((\d+)\+j\)\)', checks):
    tables.extend(range(int(lo), int(lo)+int(width)))
assert tables == list(range(1,145))
slices = {}
for k, start, width in re.findall(r'\(\(\(successors (\d+)\).drop (\d+)\).take (\d+)\).all', checks):
    slices.setdefault(int(k), []).append((int(start), int(width)))
for k in range(3, 13):
    count = sum(n*(n-1)%k == 0 for n in range(k+1,145))
    covered = [i for start,width in slices[k] for i in range(start,min(start+width,count))]
    assert covered == list(range(count))
whole = [int(k) for k in re.findall(r'theorem line\d+ : check (\d+) = true := rfl', checks)]
assert whole == list(range(13,145))

expected = {'SmallProjectiveOrders.Checks.' + name for name in re.findall(r'^theorem (\w+) :', checks, re.M)}
expected.add('SmallProjectiveOrders.negative136')
assert re.findall(r'^theorem (\w+) :', defs, re.M) == ['negative136']
assert set(re.findall(r'^#print axioms (\S+)', checks, re.M)) == expected
assert len(expected) == 569
compile_mods = list(mods)
if args.checks_per_process < 0:
    parser.error('--checks-per-process must be nonnegative')
if args.checks_per_process:
    lines = checks.splitlines()
    theorem_lines = [line for line in lines if line.startswith('theorem ')]
    before = lines[:next(i for i,line in enumerate(lines) if line.startswith('theorem '))]
    assert all(line.endswith(' := rfl') for line in theorem_lines)
    assert all(not line or line.startswith(('theorem ','end ','#print axioms '))
               for line in lines[len(before):])
    compile_mods = [mods[0]]
    for i in range(0,len(theorem_lines),args.checks_per_process):
        chunk = theorem_lines[i:i+args.checks_per_process]
        names = ['SmallProjectiveOrders.Checks.'+line.split(' ',2)[1] for line in chunk]
        if i == 0:
            names.append('SmallProjectiveOrders.negative136')
        module = f'SmallProjectivePart{i:03}'
        body = before + chunk + ['end SmallProjectiveOrders.Checks',''] + [
            '#print axioms '+name for name in names]
        (stage/(module+'.lean')).write_text('\n'.join(body)+'\n')
        compile_mods.append(module)
receipt = {'lean_git_hash':git_hash,'lean_version':version,'source_sha256':hashes,
           'checks_per_process':args.checks_per_process,'commands':[]}
def save():
    (out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
for mod in compile_mods:
    cmd = [lean,'-j1','-R',str(stage)]
    if mod == mods[0]:
        cmd.extend(['-o',str(stage/(mod+'.olean'))])
    cmd.append(str(stage/(mod+'.lean')))
    log = out/(mod+'.log')
    row = {'argv':cmd,'cwd':str(stage),'stdout_stderr':log.name,'started_unix':time.time()}
    receipt['commands'].append(row)
    save()
    with log.open('w') as f:
        proc = subprocess.run(cmd,cwd=stage,env=env,stdout=f,stderr=subprocess.STDOUT)
    row.update(exit_status=proc.returncode,seconds=round(time.time()-row['started_unix'],3),
               raw_log_sha256=sha256(log.read_bytes()).hexdigest())
    save()
    if proc.returncode:
        raise SystemExit(f'{mod} returned {proc.returncode}. See {log}.')
observed = {}
audit_lines = [line for mod in compile_mods[1:] for line in (out/(mod+'.log')).read_text().splitlines()]
for line in audit_lines:
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",line)
    if not m:
        raise SystemExit('Unexpected compiler output: '+line)
    assert m[1] not in observed
    observed[m[1]] = [a.strip() for a in (m[2] or '').split(',') if a.strip()]
assert set(observed) == expected
assert not {a for axioms in observed.values() for a in axioms} - {'propext','Classical.choice','Quot.sound'}
receipt['axiom_union'] = sorted({a for ax in observed.values() for a in ax})
receipt['declarations'] = len(observed)
receipt['status'] = 'verified'
(out/'axioms.json').write_text(json.dumps(observed,indent=2)+'\n')
save()
print(f'Verified {len(observed)} declarations. Receipt in {out}.')
