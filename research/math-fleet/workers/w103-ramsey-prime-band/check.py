"""Compile the exact Ramsey research sources against pinned formal-conjectures and Mathlib."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import time

repo, formal, math, receipt = map(lambda s: Path(s).resolve(), sys.argv[1:])
packet = Path(__file__).resolve().parent
receipt.mkdir(parents=True, exist_ok=True)
sources = receipt / 'sources'
objects = receipt / 'objects'
logs = receipt / 'logs'
for folder in (sources, objects, logs):
    folder.mkdir(exist_ok=True)
target = {
    'ApexRamsey': ['at_order','prime_band','leaves_119','leaves_134','order_132','order_182'],
    'ApexExtremal': ['even_degree','degree_upper','maximum_degree','exact_directed'],
    'ApexMinimum': ['directed_lower','order','forces_low_degree'],
    'ApexEndpointNeighbors': ['minimum'],
    'ApexEndpointOrder': ['at_order','excludes_blue_star','witness'],
    'ApexPlatformRamsey': ['lower','upper','two_values','two_deletions'],
}
wf_base = '9d1f0132d956ee086a3be952533e94b569dcf444'
formal_sha = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
math_sha = '0df444a360eaa60ab8c11dca51a86af692955474'
allowed = {'propext','Classical.choice','Quot.sound'}
hashfile = lambda f: sha256(f.read_bytes()).hexdigest()
def cmd(argv,cwd,**args):
    return subprocess.check_output(argv,cwd=cwd,text=True,**args).strip()
def log_json():
    (receipt/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
report = {'scope':'Focused research verification of the Ramsey source, including native graphRamsey',
          'candidate_head':cmd(['git','rev-parse','HEAD'],repo),'research_base':wf_base,
          'formal_base':cmd(['git','rev-parse','HEAD'],formal),'mathlib_base_expected':math_sha,
          'steps':{},'direct_sources':{},'verification':'incomplete'}
log_json()
assert report['formal_base']==formal_sha
tracked = cmd(['git','ls-tree','-r','--name-only',wf_base],repo).splitlines()
module_manifest = 'research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/turan/modules.json'
known = json.loads(cmd(['git','show',wf_base+':'+module_manifest],repo))
local = {}
for rel in tracked:
    if not rel.endswith('.lean'): continue
    key = Path(rel).stem
    local.setdefault(key,[]).append(rel)
import_re = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)',re.M)
binding = json.loads((packet/'source-sha256.json').read_text())
formal_modules=set()
math_modules=set()
stage_order=[]
def collect(name):
    if name in report['direct_sources']: return
    if name=='Mathlib' or name.startswith('Mathlib.'):
        math_modules.add(name);return
    if name.startswith(('FormalConjecturesForMathlib.','FormalConjectures.')):
        formal_modules.add(name);return
    if name in ('Init','Lean','Std') or name.startswith(('Init.','Lean.','Std.','Batteries.','Aesop.','Qq.','Plausible.','LeanSearchClient.')):
        return
    uploaded=packet/(name+'.lean')
    if uploaded.is_file():
        raw=uploaded.read_bytes()
        assert sha256(raw).hexdigest()==binding[name],name
        provenance=str(uploaded.relative_to(repo))
    else:
        choices=[known[name]] if name in known else local.get(name,[])
        w=[f for f in choices if '/w103/' in f]
        if w:choices=w
        if not choices:raise ValueError('Cannot locate local module '+name)
        texts={rel:subprocess.check_output(['git','show',wf_base+':'+rel],cwd=repo) for rel in choices}
        if len(set(texts.values()))!=1:raise ValueError('Ambiguous local module '+name+': '+str(choices))
        provenance,raw=next(iter(texts.items()))
        if name in {'RamseyColorings','RamseyThreshold'}:
            raw=(repo/provenance).read_bytes()
            assert sha256(raw).hexdigest()==binding[name],name
    original=sha256(raw).hexdigest()
    (sources/(name+'.lean')).write_bytes(raw)
    report['direct_sources'][name]={'path':provenance,'original_sha256':original,'staged_sha256':sha256(raw).hexdigest()}
    for dep in import_re.findall(raw.decode()):collect(dep)
    stage_order.append(name)
analytic={'RelativePrimes','PrimeDensity','TuranLimit','RegularTuran','RamseyDensity'}
for name in known:
    if name not in analytic: collect(name)
for name in target:collect(name)
report['order']=stage_order
seen=set()
formal_order=[]
def recurse_formal(name):
    if name in seen:return
    seen.add(name)
    f=formal/Path(*name.split('.')).with_suffix('.lean')
    for dep in import_re.findall(f.read_text()):
        if dep=='Mathlib' or dep.startswith('Mathlib.'):math_modules.add(dep)
        elif dep.startswith(('FormalConjecturesForMathlib.','FormalConjectures.')):recurse_formal(dep)
    formal_order.append(name)
for name in formal_modules:recurse_formal(name)
log_json()
def action(key,argv,cwd,env=None,timeout=1800):
    t=time.monotonic()
    with (logs/(key+'.txt')).open('w') as fh:
        result=subprocess.run(argv,cwd=cwd,env=env,stdout=fh,stderr=subprocess.STDOUT,timeout=timeout)
    report['steps'][key]={'exit':result.returncode,'elapsed_seconds':round(time.monotonic()-t,3),
                          'stdout_sha256':hashfile(logs/(key+'.txt'))}
    log_json()
    if result.returncode:
        print((logs/(key+'.txt')).read_text()[-12000:],flush=True)
        report['verification']='failure at '+key
        log_json()
        raise SystemExit(result.returncode)
print('Local modules:',stage_order,'native dependencies:',sorted(formal_modules),flush=True)
report['mathlib_base']=cmd(['git','rev-parse','HEAD'],math)
assert report['mathlib_base']==math_sha
assert (formal/'lean-toolchain').read_text()==(math/'lean-toolchain').read_text()
args=[] if 'Mathlib' in math_modules else [name.replace('.','/')+'.lean' for name in sorted(math_modules)]
for attempt in range(1,4):
    try:
        action('mathlib-cache-'+str(attempt),['lake','exe','cache','get',*args],math)
        break
    except SystemExit:
        if attempt==3:raise
        time.sleep(15)
report['verification']='checking'
native=cmd(['elan','which','lean'],math)
report['compiler']=cmd([native,'--version'],math)
assert 'version 4.33.1' in report['compiler']
lean_paths=cmd(['lake','env','printenv','LEAN_PATH'],math).split(os.pathsep)
lean_paths=[str((math/Path(v)).resolve()) for v in lean_paths if v]
env={**os.environ,'LEAN_PATH':os.pathsep.join([str(objects),*lean_paths])}
for name in formal_order:
    rel=Path(*name.split('.')).with_suffix('.lean')
    source=sources/rel
    source.parent.mkdir(exist_ok=True,parents=True)
    source.write_bytes((formal/rel).read_bytes())
    obj=(objects/rel).with_suffix('.olean')
    obj.parent.mkdir(exist_ok=True,parents=True)
    action(name,[native,'-j1','-o',str(obj),str(rel)],sources,env)
    report['direct_sources'][name]={'path':str(rel),'formal_sha256':hashfile(source),'object_sha256':hashfile(obj)}
for name in stage_order:
    print('Checking',name,flush=True)
    action(name,[native,'-j1','-o',str(objects/(name+'.olean')),name+'.lean'],sources,env)
    log=(logs/(name+'.txt')).read_text()
    if 'declaration uses \'sorry\'' in log:raise ValueError('unexpected sorry in '+name)
    axiom_reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log)
    unexpected={a.strip() for line in axiom_reports for a in line.split(',') if a.strip() not in allowed}
    assert not unexpected and 'sorryAx' not in log,(name,unexpected)
    report['direct_sources'][name]['object_sha256']=hashfile(objects/(name+'.olean'))
symbols=['Ramsey552.'+name+'.'+th for name,ths in target.items() for th in ths]
probe=''.join('import '+name+'\n' for name in target)+''.join('#print axioms '+s+'\n' for s in symbols)
(sources/'Reimport.lean').write_text(probe)
action('Reimport',[native,'-j1','Reimport.lean'],sources,env)
audit=(logs/'Reimport.txt').read_text()
for sym in symbols:
    m=re.search("'"+re.escape(sym)+r"' depends on axioms: \[([^\]]*)\]",audit)
    assert m and set(m[1].split(', '))<=allowed,(sym,m[1] if m else '')
report['verification']='accepted'
report['checked_theorems']=symbols
report['allowed_axioms']=sorted(allowed)
log_json()
print('Accepted',len(symbols),'declarations on the pinned native toolchain.',flush=True)
