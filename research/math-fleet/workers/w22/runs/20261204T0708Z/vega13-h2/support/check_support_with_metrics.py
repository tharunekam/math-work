"""Run inside `lake env python3` from the pinned Formal Conjectures checkout."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import sys
import time
import resource

source=Path(sys.argv[1]).resolve()
root=Path(__file__).resolve().parent
runtime=root.parents[1]
env=os.environ.copy()
env['LEAN_PATH']=str(root)+os.pathsep+str(root.parent/'lean')+os.pathsep+env.get('LEAN_PATH','')
before=source.read_bytes();start=datetime.datetime.now(datetime.timezone.utc).isoformat()
command=['lean','-j','1','--root='+str(root),'-o',str(source.with_suffix('.olean')),str(source)]
version=subprocess.run(['lean','--version'],env=env,capture_output=True,text=True,check=True).stdout.strip()
scope={
    'Cell17Quads':'All 91 symmetric coefficients of the five concrete graph pullbacks for cell 17 imply the ordered cost margin. Row and context bridge obligations are separate.',
    'FlatVega':'Every one of the 169 graph adjacency entries agrees with the upstream Vega presentation; any flat sparse half transports back to the exact Vertex graph.',
    'FlatTransport':'A sparse half and its exact ordered energy transport across an explicit graph isomorphism.',
    'Cell17Flat':'A complete kernel proof of a sparse half for the concrete 13-vertex bitmask graph under exactly the 43 cell-17 linear forms and unit weight. Canonical form and region correspondence are separate.',
    'Cell17Factored':'Check the full five-policy cell 17 quadratic margin with two certified integer graph matrix products per policy; row and context are separately verified.',
    'AffineLeafProgram':'Shared soundness of an entire concrete affine leaf: checked capacities, graph factor tables, square/product/density generators and residual inequalities imply an admissible half with no external arithmetic trust.',
    'FactorPullback':'Factor the integer ordered-energy pullback as A transpose times the graph-neighbor table; cached matrix tables require exact identities.',
    'AffineEnergy':'Matrix pullback evaluates to the actual ordered graph energy. A positive integer combination of cleared margins yields a half. Generic soundness.',
    'AffineSelectors':'An integer affine policy with exact column sums and row bounds gives an actual half; a positive finite mixture suffices. Generic soundness only.',
    'GraphMatrixBridge':'All indexed integer endpoint matrices evaluate to their exact canonical graph margins; not a complete H2 proof.',
    'NormalizedTemplateCore':'A single linear capacity bound and quadratic margin on a finite template yield an explicit sparse half; not an exhaustive H2 proof.',
    'NormalizedTemplate':'A capacity and quadratic margin yield a half by normalizing a vertex-weight template; not an exhaustive H2 cover.',
    'CrownBasic':'Five valid finite graph templates and their sufficient mass bound; not an exhaustive H2 cover.',
    'ThresholdPartition':'Exact exhaustive outer split retains both the true mass threshold and the failed availability bound; every strong branch implies the previously verified broad region.',
    'StrongPartition':'The exact canonical H2 follows from all strengthened complementary cells, retaining both true-bit inequalities.',
    'OuterPartition':'The positive crown regions are solved and the exact H2 target reduces to the 32 stated complement cells; those cells are separate obligations.',
    'GraphLeaf00':'One concrete complete sparse-half conclusion under its exact leaf assumptions; not all case0 or H2 weights.',
}.get(source.stem,'Generated conditional polynomial certificate leaf only; no complete H2 coverage claim.')
source.with_suffix('.running.json').write_text(json.dumps({'started_utc':start,'command':command,'scope':scope})+'\n')
with source.with_suffix('.stdout').open('w') as out, source.with_suffix('.stderr').open('w') as err:
    proc=subprocess.Popen(command,env=env,stdout=out,stderr=err)
    started=time.monotonic();peak_kib=0; ticks=os.sysconf('SC_CLK_TCK')
    while True:
        try:
            code=proc.wait(timeout=8);break
        except subprocess.TimeoutExpired:
            elapsed=time.monotonic()-started
            if elapsed>1800:
                proc.kill();proc.wait();code=124;break
            try:
                fields=Path('/proc',str(proc.pid),'stat').read_text().split();cpu=(int(fields[13])+int(fields[14]))/ticks
                mem=Path('/proc',str(proc.pid),'status').read_text().splitlines()
                peak_kib=max(peak_kib,int(next(i for i in mem if i.startswith('VmHWM:')).split()[1]))
                source.with_suffix('.progress.json').write_text(json.dumps({'elapsed_seconds':round(elapsed,2),'cpu_seconds':round(cpu,2),'max_rss_kib':peak_kib,'source_sha256':hashlib.sha256(before).hexdigest()})+'\n')
            except (OSError,StopIteration):pass
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)

stdout=source.with_suffix('.stdout').read_text();stderr=source.with_suffix('.stderr').read_text()
receipt={'scope':scope,
         'source_path':str(source),'source_sha256':hashlib.sha256(before).hexdigest(),
         'source_unchanged':before==source.read_bytes(),'command':command,
         'outer_command':['lake','env','python3',str(Path(__file__).resolve()),str(source)],
         'cwd':str(Path.cwd()),'extra_LEAN_PATH':[str(root),str(root.parent/'lean')],
         'started_utc':start,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
         'lean_version':version,
         'formal_conjectures_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
         'mathlib_commit':subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip(),
         'canonical_upstream_commit':'82b358912c68906bd33f35f76a04e33fe0be2c9e',
         'exit_code':code,'user_cpu_seconds':usage.ru_utime,'system_cpu_seconds':usage.ru_stime,'max_child_rss_kib':usage.ru_maxrss,'wall_seconds':round(time.monotonic()-started,3),'stdout':stdout,'stderr':stderr}
source.with_suffix('.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
source.with_suffix('.running.json').unlink(missing_ok=True)
source.with_suffix('.progress.json').unlink(missing_ok=True)
print(json.dumps({k:v for k,v in receipt.items() if k not in ['stdout','stderr']}),flush=True)
print(stdout[-8000:],flush=True)
print(stderr[-1000:],flush=True)
sys.exit(code)
