"""Kernel-check the named finite-occupancy helper against the shared pinned runtime."""
from datetime import datetime,timezone
from hashlib import sha256
import json,re,shutil,subprocess,sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
runtime=HERE.parents[2]/'verifier'
staging=runtime/'scratch-modules'
module=sys.argv[1]
assert module in {'FiniteBinOccupancy','BinaryHammingVolume','EndpointBinMoments','HammingWindowExtremum','HammingGeometricMoment','CoinBinPairBudget','BinPriceChord','CenteredBinOccupancy','DyadicResidualCost','HammingEndpointMass','CorridorBinArithmetic','BinaryAdjacentHistogram','PriceFastBenchmark','FastBinCore','BinGateHeight20','AllShiftBins','ReflectedCoinWindow','SlabArithmetic','PhysicalBinBounds','SlabChecker','RegularWindowBins','RegularGateSemantics','RationalPressureArithmetic'}
src=HERE/f'{module}.lean';staged=staging/src.name
obj=staging/'out'/f'{module}.olean';log=HERE/f'{module}.log'
digest=lambda p:sha256(p.read_bytes()).hexdigest()
shutil.copyfile(src,staged)
start=datetime.now(timezone.utc).isoformat()
command=[str(runtime/'run.sh'),'probe',module]
for _ in range(12):
    with log.open('w') as out:r=subprocess.run(command,stdout=out,stderr=subprocess.STDOUT,timeout=600)
    if r.returncode!=75:break
print(log.read_text(),end='',flush=True)
if r.returncode:raise SystemExit(r.returncode)
assert digest(src)==digest(staged)
reports=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log.read_text(),re.S))
for n in re.findall(r"'([^']+)' does not depend on any axioms",log.read_text()):reports[n]=''
names=re.findall(r'^#print axioms (\S+)',src.read_text(),re.M)
assert names and set(names)==set(reports)
axioms={n:[a.strip() for a in v.split(',') if a.strip()] for n,v in reports.items()}
assert all(set(ax)<= {'propext','Classical.choice','Quot.sound'} for ax in axioms.values())
pins=json.loads((runtime/'pins.json').read_bytes())
imports={}
for name in re.findall(r'^import (\S+)',src.read_text(),re.M):
    if name.startswith('Mathlib'):continue
    depdir=next(d for d in [HERE,HERE.parent/'rank-two',HERE.parent/'root-assembly',HERE.parent/'exact-dual'] if (d/f'{name}.lean').exists())
    p=depdir/f'{name}-receipt.json';dep=json.loads(p.read_bytes())
    assert dep['exit_code']==0 and dep['source_sha256']==digest(depdir/f'{name}.lean')
    assert dep['olean_sha256']==digest(staging/'out'/f'{name}.olean')
    imports[name]=digest(p)
result={'scope':'finite arithmetic support for the MO489584 rank corridors','root_verdict':None,
        'exit_code':0,'start_utc':start,'finish_utc':datetime.now(timezone.utc).isoformat(),
        'lean':pins['lean_version'],'mathlib':pins['package_revisions']['mathlib'],
        'formal_conjectures':pins['fc_commit'],'command':command,'source_sha256':digest(src),
        'olean_sha256':digest(obj),'log_sha256':digest(log),'axioms':axioms,'local_import_receipts':imports}
(HERE/f'{module}-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
