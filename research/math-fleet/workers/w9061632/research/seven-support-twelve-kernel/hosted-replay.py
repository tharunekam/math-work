"""Replay original Lean on all 352 twelve-point incidence partitions."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

project = Path.cwd()
own = project/'research/math-fleet/workers/w9061632/research/seven-support-twelve-kernel'
rank = project/'rank33/research/math-fleet/workers/w9061633/research/rank-seven'
pub = project/'merged/research/lefttosolve/Erdos19.erdos_19'
sources = [own, pub/'support-twelve-exact-index/seven-lines', rank, rank/'batches',
           pub/'full-support-census/sharp/exact/kernel-285',
           project/'sort/research/math-fleet/workers/w9061618/research']
out = project/'kernel-coverage'
out.mkdir(exist_ok=True)
report = out/'receipts'
report.mkdir(exist_ok=True)
exe = str(Path(sys.argv[1]).resolve())
stamp = subprocess.check_output([exe,'--version'],text=True)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in stamp
(report/'version.txt').write_text(stamp)
for generator in ['emit-batches.py','emit-core-layers.py']:
    subprocess.run([sys.executable,str(rank/generator)],check=True)
for name in ['models-7.json','generate-seven-witnesses.py','emit-seven-kernel.py']:
    src=next(base/name for base in sources if (base/name).is_file())
    shutil.copyfile(src,out/name)
for args in [['generate-seven-witnesses.py',str(rank/'batches/SevenCoreParts.lean')],['emit-seven-kernel.py']]:
    subprocess.run([sys.executable,*args],cwd=out,check=True)
groups = json.loads((out/'rank-seven-witnesses.json').read_bytes())
assert len(groups) == 352 and sum(len(words) for _,words in groups)==14130
shutil.copyfile(out/'rank-seven-witnesses.json',report/'position-witnesses.json')

def compile(module):
    source = out/(module+'.lean')
    if not source.exists():
        donor=next(base/source.name for base in sources if (base/source.name).is_file())
        shutil.copyfile(donor,source)
    olean=out/(module+'.olean')
    line=[exe,'-j1','-DElab.async=false','-DwarningAsError=true','--json','-o',olean.name,source.name]
    run=subprocess.run(line,cwd=out,env={**os.environ,'LEAN_PATH':str(out)},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=run.stdout.decode(errors='replace')
    (report/(module+'.jsonl')).write_text(log)
    forbidden = any(w in log for w in ['sorryAx','Lean.ofReduceBool','Lean.trustCompiler','"severity":"error"'])
    receipt=dict(module=module,exit=run.returncode,sourceSha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                 oleanSha256=hashlib.sha256(olean.read_bytes()).hexdigest() if olean.exists() else None)
    (report/(module+'.result.json')).write_text(json.dumps(receipt)+'\n')
    if run.returncode or forbidden or not olean.exists():
        raise RuntimeError(module+' failed\n'+log[:4500])
    print(module+' passed', flush=True)
for module in ['E19KernelSort','E19Packed','E19SevenExisting','ExactPartition','SevenEnumerate','SevenOrbitTable',
               'SevenInput','SevenPromotion','SevenColumns','SevenPrivateSites','SevenSelection','SevenObserved',
               'E19SupportCapacity','E19TwelveOrbit','E19TwelveQuick','SevenOrbitSound','SevenCoreParts']:
    compile(module)
# Each native worker writes to a separate source, result, and object.
with ThreadPoolExecutor(max_workers=2) as pool:
    list(pool.map(compile,[f'E19OrbitCore{i:03d}' for i in range(352)]))
for module in [*[f'E19OrbitGroup{g:02d}' for g in range(22)],'SevenCoreStep',
               *[f'SevenCoreLayer{d:02d}' for d in range(14)],'SevenLiteralCores','E19OrbitAll']:
    compile(module)
for module in ['SevenGeometry','SevenUnique','SevenDegrees','SevenCost','SevenMarkedIncidence','SevenOptions',
               'E19SevenGeometryAt','E19Canonical','SevenBits','SevenRelabel','SevenFiniteRelabel',
               'E19SevenPhysicalTransport','E19SevenPhysicalClassified']:
    compile(module)
print('Original kernel accepted 14,130 concrete seven-line forms, all 352 exhaustive partitions and physical transport.')
