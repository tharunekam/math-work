"""Replay the finite physical coverage theorems using the stock Lean kernel."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

suite = Path(sys.argv[1]).resolve()
build = Path('build').resolve()
evidence = Path('receipt').resolve()
build.mkdir(exist_ok=True)
evidence.mkdir(exist_ok=True)
proofs = list(suite.glob('Erdos142*.lean'))
assert len(proofs) == 1
assert hashlib.sha256(proofs[0].read_bytes()).hexdigest() == '9fe4bd786992761497d9c4525c518547b44e7f0f820813d0caec323cfc5f2fdd'
subprocess.run(['node', str(suite/'shard.mjs'), str(proofs[0]), str(build)], check=True)
old = (suite/'suffix-fourteen'/'PhysicalSuffixFourteen.lean').read_text()
chunks = re.split(r'^-- (R14\w+)$',old,flags=re.M)
blocks = dict(zip(chunks[1::2],chunks[2::2]))
(build/'R14Basic.lean').write_text('import H1Masks\n\n' + blocks['R14Basic'].lstrip())
extras = {
    'H1Rank13FourSites': 'windows/rank13',
    'Rank12RequiredPair': 'windows/rank12',
    'Rank12SingletonCover': 'windows/rank12',
    'Rank14PhysicalCover': 'suffix-fourteen/physical-cover',
}
for name, folder in extras.items():
    shutil.copyfile(suite/folder/(name+'.lean'), build/(name+'.lean'))
deps = {
    'H1Physical': [], 'H1Masks': ['H1Physical'], 'H1Left': ['H1Masks'], 'H1Right': ['H1Masks'],
    'H1Test': ['H1Left','H1Right'], 'R14Basic': ['H1Masks'], 'H1Rank13FourSites': ['H1Physical'],
    'Rank12RequiredPair': ['H1Rank13FourSites'], 'Rank12SingletonCover': ['Rank12RequiredPair'],
    'Rank14PhysicalCover': ['H1Test','R14Basic','H1Rank13FourSites'],
}
stock = subprocess.check_output(['lean','--version'],text=True).strip()
assert '4.33.1' in stock and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in stock
env = dict(os.environ,LEAN_PATH=str(build))
reports = {}
acceptable = {'propext','Classical.choice','Quot.sound'}
for name,parents in deps.items():
    failed = [p for p in parents if not reports[p]['accepted']]
    if failed:
        reports[name] = {'accepted':False,'blocked_by':failed}
        continue
    src = build/(name+'.lean')
    olean = build/(name+'.olean')
    log = evidence/(name+'.log')
    cmd = ['lean','-j1','-M5400','-DwarningAsError=true','-o',olean.name,src.name]
    started = time.monotonic()
    with log.open('wb') as output:
        try:
            code = subprocess.run(cmd,cwd=build,env=env,stdout=output,stderr=subprocess.STDOUT,timeout=2700).returncode
        except subprocess.TimeoutExpired:
            code = None
    raw = log.read_text(errors='replace')
    lists = re.findall(r'depends on axioms:\s*\[([^\]]*)\]',raw)
    axioms = sorted({a.strip() for group in lists for a in group.split(',') if a.strip()})
    audited = '#print axioms' not in src.read_text() or bool(lists) or 'does not depend on any axioms' in raw
    good = code==0 and olean.exists() and audited and 'sorryAx' not in raw and set(axioms)<=acceptable
    reports[name] = dict(accepted=good,exit=code,source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                         olean_sha256=hashlib.sha256(olean.read_bytes()).hexdigest() if good else None,
                         seconds=round(time.monotonic()-started,3),axioms=axioms,command=cmd)
    (evidence/'stock.json').write_text(json.dumps({'lean':stock,'modules':reports},indent=2)+'\n')
    print(name,good,code,axioms,flush=True)
    if not good:print(raw[-2000:],flush=True)
(evidence/'stock.json').write_text(json.dumps({'lean':stock,'modules':reports},indent=2)+'\n')
sys.exit(0 if all(r['accepted'] for r in reports.values()) else 1)
