"""Search a few reproducible seeds and preserve the smallest independently replayed proof."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys
from solve_case import SUPPORT, WORKER

label = sys.argv[1]
assert label in ('root','0120','0121')
for name, blob in json.loads((WORKER/'support.json').read_bytes()).items():
    actual = subprocess.check_output(['git','hash-object',str(SUPPORT/name)], text=True).strip()
    assert actual == blob, name
best = None
out = WORKER.parent/'generated'/label
out.mkdir(parents=True, exist_ok=True)
for seed in (7,19,3,11,23,42,2,31):
    seed = str(seed)
    subprocess.run([sys.executable,str(WORKER/'solve_case.py'),label,seed,os.environ['E107_CADICAL']],check=True)
    subprocess.run([sys.executable,str(WORKER/'render.py'),label,seed],check=True)
    case = WORKER/'cases'/label/seed
    report = json.loads((case/'candidate.json').read_text())
    receipt = json.loads((case/'receipt.json').read_text())
    if best is None or report['source_bytes'] < best:
        for name in ('candidate.lean','candidate.json','receipt.json'):
            shutil.copyfile(case/name,out/name)
        shutil.copyfile(case/receipt['file'],out/'certificate.lrat.gz')
        best = report['source_bytes']
        print(f'{label}: kept {best} bytes after seed {seed}',flush=True)
    if best <= 524288:
        break
