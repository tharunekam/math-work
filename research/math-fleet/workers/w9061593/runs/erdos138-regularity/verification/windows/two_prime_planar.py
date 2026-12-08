"""Kernel-check the requested immutable research graph and audit each selected export."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

source_sha = 'a25c3f00971b38b5834a5641e49a49090a72dbd4'
audits = {
    "TwoPrimeOriginalScalarBohrCharts": [
        "E138Regularity.PhysicalProbeSampling.two_prime_original_scalar_bohr_charts"
    ],
    "DisjointCompleteTruePhysicalPackages": [
        "E138Regularity.PhysicalProbeSampling.disjoint_complete_sized_true_physical_packages"
    ],
    "StraightenManyTruePlanarInputs": [
        "E138Regularity.PhysicalProbeSampling.straighten_many_true_planar_inputs"
    ],
    "PositiveInheritedOriginalAffineRows": [
        "E138Regularity.PhysicalProbeSampling.positive_inherited_original_affine_rows"
    ],
    "RoundedRegisteredOriginalPlanarStage": [
        "E138Regularity.PhysicalProbeSampling.rounded_registered_original_planar_stage"
    ],
    "RegisterPositiveTruePlanarPackage": [
        "E138Regularity.PhysicalProbeSampling.register_positive_true_planar_package"
    ]
}
if len(sys.argv) == 2:
    request = json.loads(Path(sys.argv[1]).read_bytes())
    source_sha = request['source']
    audits = request['audits']
root = Path.cwd()
formal = root / 'formal'
sources = root / 'sources'
relative = 'research/math-fleet/workers/w9061593/runs/erdos138-regularity/lean'
modules = sources / relative
result = root / 'results'
oleans = result / 'modules'
oleans.mkdir(parents=True, exist_ok=True)
bin_dir = Path(os.environ.get('E138_NATIVE_BIN') or os.environ['E138_WIN_BIN'])
lean = bin_dir / ('lean.exe' if os.name == 'nt' else 'lean')
lake = bin_dir / ('lake.exe' if os.name == 'nt' else 'lake')
env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ['PATH'], LEAN_NUM_THREADS='2')
def output(*args, cwd):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True, encoding='utf-8').strip()
assert output('git', 'rev-parse', 'HEAD', cwd=sources) == source_sha
assert output('git', 'status', '--porcelain', cwd=sources) == ''
assert output('git', 'rev-parse', 'HEAD', cwd=formal) == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert output('git', 'rev-parse', 'HEAD', cwd=formal / '.lake/packages/mathlib') == '0df444a360eaa60ab8c11dca51a86af692955474'
version = output(str(lean), '--version', cwd=formal)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
paths = output(str(lake), 'env', sys.executable, '-I', '-c',
               "import os; print(os.environ['LEAN_PATH'])", cwd=formal)
env['LEAN_PATH'] = os.pathsep.join([str(oleans), *(str((formal/p).resolve()) for p in paths.split(os.pathsep) if p)])
manifest = {}
for line in output('git', 'ls-tree', '-r', source_sha + ':' + relative, cwd=sources).splitlines():
    metadata, path = line.split('\t', 1)
    if '/' not in path and path.endswith('.lean'):
        manifest[path[:-5]] = metadata.split()[2]
spec = re.compile(r'^(?:(?:private|public|meta)\s+)*import[ \t]+([^\n]+)', re.M)
order, prerequisites, state = [], {}, {}
def visit(name):
    if name in prerequisites:
        return
    data = (modules/(name+'.lean')).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == manifest[name], name
    deps = list(dict.fromkeys(d for space in spec.findall(data.decode('utf-8')) for d in space.split() if d in manifest))
    prerequisites[name] = deps
    for d in deps:
        visit(d)
    order.append(name)
for name in audits:
    visit(name)
(result/'plan.json').write_text(json.dumps({'source':source_sha,'kernel':version,'order':order,'audits':audits,
    'blobs':{n:manifest[n] for n in order}}, indent=2)+'\n', encoding='utf-8')
print('Independent targets', list(audits), 'transitive module count', len(order), flush=True)
def record(name, value):
    state[name] = value['accepted']
    (result/(name+'-receipt.json')).write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')
for name in order:
    failed = [d for d in prerequisites[name] if not state[d]]
    if failed:
        print(name,'skipped',failed,flush=True)
        record(name,dict(module=name,accepted=False,failed_imports=failed))
        continue
    src = modules/(name+'.lean')
    args = [str(lean), '-j2', '--root=.', '-DwarningAsError=true','-DautoImplicit=false',
            '-o',str(oleans/(name+'.olean')),src.name]
    now=time.monotonic()
    try:
        run=subprocess.run(args,cwd=modules,env=env,capture_output=True,text=True,encoding='utf-8',timeout=1800)
        status,log=run.returncode,run.stdout+run.stderr
    except subprocess.TimeoutExpired:
        status,log=124,'Target exceeded its 1800-second compiler allowance.'
    print(name,status,round(time.monotonic()-now,1),log,flush=True)
    record(name,dict(module=name,source=source_sha,git_blob=manifest[name],kernel=version,
                     command=args,exit=status,stdout_and_stderr=log,accepted=(status==0)))
allowed={'propext','Classical.choice','Quot.sound'}
for name, terms in audits.items():
    if not state[name]:
        continue
    audit_path=result/('Audit'+name+'.lean')
    audit_path.write_text('import '+name+'\nset_option pp.fullNames true\n'+
                          ''.join('#print axioms '+term+'\n' for term in terms), encoding='utf-8')
    args=[str(lean),'-j2','--root=.','-DwarningAsError=true',audit_path.name]
    proc=subprocess.run(args,cwd=result,env=env,capture_output=True,text=True,encoding='utf-8',timeout=500)
    log=proc.stdout+proc.stderr
    marks={}
    for term in terms:
        match=re.search("'"+re.escape(term)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log)
        marks[term]=None if match is None else sorted(x.strip() for x in (match.group(1) or '').split(',') if x.strip())
    ok=proc.returncode==0 and all(items is not None and set(items)<=allowed for items in marks.values())
    record('Audit'+name,dict(source=source_sha,command=args,exit=proc.returncode,stdout_and_stderr=log,
                             axioms=marks,accepted=ok))
    print('Audit',name,ok,log,flush=True)
if not all(state.values()):
    raise SystemExit(1)
