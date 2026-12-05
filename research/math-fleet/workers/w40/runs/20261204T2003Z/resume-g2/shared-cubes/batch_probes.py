"""Compile all new failed-literal geometric cells in a disjoint partition and save their kernel receipts."""
import argparse
import hashlib
import json
import lzma
import os
import re
import subprocess
import time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
from shutil import which

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('packet',type=Path);p.add_argument('output',type=Path);p.add_argument('partition',type=int)
p.add_argument('--parts',type=int,default=32);p.add_argument('--jobs',type=int,default=1)
p.add_argument('--limit',type=int,default=0);a=p.parse_args()
packet=a.packet.resolve();here=packet/'shared-cubes';out=a.output.resolve();out.mkdir(exist_ok=True,parents=True)
source=next((packet/'occurrence-queue/serial-variant').glob('*.lean.xz'))
original=lzma.decompress(source.read_bytes())
digest=lambda b:hashlib.sha256(b).hexdigest()
assert digest(original)=='7e6e40f853c92e50fde340e5b1b89481c230213fb9398ea1b3d9142f278b0c6b'
environment=dict(os.environ,LEAN_PATH=str(out));lean=which('lean')
if lean is None:raise SystemExit('Lean executable missing')
version=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in version
s=original.decode().split('namespace W40MaskSolver',1)[0].split('\n',1)[1]
sections=['dense-refuter/MaskSolver.lean','dense-refuter/GuardedRows.lean',
          'dense-refuter/DenseInverse.lean','dense-refuter/RankedRows.lean','shared-cubes/ProbeRules.lean']
for name in sections:
    s+='\n'+'\n'.join(line for line in (packet/name).read_text().splitlines() if not line.startswith('import '))+'\n'
base=('import Init\n'+s).encode();(out/'ProbeBase.lean').write_bytes(base)
allowed={'propext','Classical.choice','Quot.sound'}
def compile(name):
    src=(out/(name+'.lean'))
    command=[lean,'-j1','-DElab.async=false','-s','131072','-o',name+'.olean',src.name]
    t=time.monotonic();run=subprocess.run(command,cwd=out,env=environment,capture_output=True,text=True)
    axioms=re.findall(r'depends on axioms: \[([^\]]*)\]',run.stdout)
    record={'module':name,'source_sha256':digest(src.read_bytes()),'command':command,'stdout':run.stdout,'stderr':run.stderr,
            'exit':run.returncode,'seconds':round(time.monotonic()-t,3),'version':version}
    dest=out/(name+'.json')
    dest.write_text(json.dumps(record,indent=2)+'\n')
    if run.returncode or not axioms or any(set(x.split(', '))-allowed for x in axioms) or 'warning:' in run.stdout:
        raise RuntimeError(name+' failed: '+(run.stdout+run.stderr)[-1500:])
    record['olean_sha256']=digest((out/(name+'.olean')).read_bytes())
    dest.write_text(json.dumps(record,indent=2)+'\n')
    return record
baserec=compile('ProbeBase')
witness=here/'1550-pairs/proofs.json.xz'
raw=lzma.decompress(witness.read_bytes());assert digest(raw)=='4ef02d18452d8bae9100a318060d912d5b3b0fd91c032326580a750d51018920'
sample=json.loads(raw);counts=json.loads((here/'1550-pairs/sizes.json').read_bytes())
previous={r['i'] for r in json.loads((packet/'occurrence-queue/next-boards/combined-manifest.json').read_bytes())}
new=sorted([(int(l[1:]),n) for l,n,k in counts if k and int(l[1:]) not in previous],key=lambda x:(-x[1],x[0]))
assert len(new)==503
planned=new[a.partition::a.parts]
if a.limit:planned=planned[-a.limit:]
# Share the authenticated, decoded corpus among all assigned cases.
variable='W40ProbeRules W40GuardedRows W40PairData W40Rules W40Reflection W40Coloring W40FullPairs'
def check_case(entry):
    i,_=entry;name='Probe'+str(i);ops=[];pending=[]
    def nums(xs):return '['+','.join(map(str,xs))+']'
    def flush():
        if pending:ops.append('.units '+nums(pending));pending.clear()
    for row in sample['P'+str(i)]:
        tag,lit,*ids=row
        if tag=='F':
            flush();ops.append('.forced '+str(2*(abs(lit)-1)+int(lit>0))+' '+nums(ids))
        elif tag=='X':pending.append(lit);flush()
        else:pending.extend(ids)
    txt=f'''import ProbeBase
namespace W40{name}
open {variable}
def ops : List Operation := [{','.join(ops)}]
abbrev p := cube (left (record {i}))
abbrev q := cube (right (record {i}))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def closed : PLift ((evaluate rankedRow ops (seed (given p q))).isNone = true) := ⟨by decide +kernel⟩
theorem target {{h : Coloring}} (a : Holds h p) (b : Holds (mirror h) q) : Target h := geometric closed.down a b
end W40{name}
#print axioms W40{name}.target
'''
    (out/(name+'.lean')).write_text(txt);return compile(name)
results={};failures={}
with ThreadPoolExecutor(max_workers=a.jobs) as workers:
    futures={workers.submit(check_case,entry):entry[0] for entry in planned}
    for future in as_completed(futures):
        i=futures[future]
        try:
            results[i]=future.result()
        except Exception as error:
            failures[i]=str(error)
ordered=[results[i] for i,_ in planned if i in results]
result={'partition':a.partition,'parts':a.parts,'planned':[i for i,n in planned],'verified':[r['module'] for r in ordered],
        'base_source':digest(base),'base_object':baserec['olean_sha256'],'witness_sha256':digest(raw),'kernel_seconds':sum(r['seconds'] for r in ordered),'version':version,'failures':failures}
(out/'partition.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
if failures:raise SystemExit(1)
