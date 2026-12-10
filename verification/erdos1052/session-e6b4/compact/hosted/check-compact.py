"""Rebuild both cofactor arguments against pinned Mathlib and the original R1 declarations."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time

# Python -I ignores PYTHONUTF8/PYTHONIOENCODING on Windows.
sys.stdout.reconfigure(encoding='utf-8')
sys.stderr.reconfigure(encoding='utf-8')

root = Path(__file__).resolve().parent
stage = Path(sys.argv[1]).resolve()
stage.mkdir(parents=True, exist_ok=True)
manifest = json.loads((root/'compact-manifest.json').read_text(encoding='utf-8'))
archive = root/'compact-sources.tar.gz'
def sha(data):
    return hashlib.sha256(data).hexdigest()
if sha(archive.read_bytes()) != manifest['sha256']:
    raise ValueError('Source archive SHA-256 mismatch')
with tarfile.open(archive,'r:gz') as tar:
    if tar.getnames() != list(manifest['sources']):
        raise ValueError('Source list differs')
    for entry in tar:
        name = Path(entry.name)
        if not entry.isfile() or name.is_absolute() or '..' in name.parts:
            raise ValueError(entry.name)
        data = tar.extractfile(entry).read()
        if sha(data) != manifest['sources'][entry.name]:
            raise ValueError(entry.name)
        (stage/name).parent.mkdir(parents=True,exist_ok=True)
        (stage/name).write_bytes(data)
# Source-bound repair for the two elaboration diagnostics from 48224873522.
# Keep the original tarball and manifest unchanged; verify them above, then
# record the exact derived bytes as the sources actually compiled.
original_sources = dict(manifest['sources'])
endpoint_name = 'CofactorCanonicalEndpoints.lean'
endpoint = stage / endpoint_name
before = endpoint.read_bytes()
if sha(before) != 'a5e51fb390583879e2a4e847a4f878cd82bdc2cc93177d07185ceb9cb9464f9f':
    raise ValueError('Unexpected original endpoint source')
old = """  have q2 : q≠2 := by intro eq; subst q; exact (by decide : ¬ 9∣2+1) nine
  have q53 : q≠53 := by intro eq; subst q; contradiction"""
new = """  have q2 : q≠2 := by
    intro eq
    have impossible : 9∣2+1 := by
      simpa only [eq] using nine
    exact (by decide : ¬ 9∣2+1) impossible
  have q53 : q≠53 := by
    intro eq
    have impossible : 53%53=2 := by
      simpa only [eq] using r53
    exact (by decide : 53%53≠2) impossible"""
old_bytes = old.encode('utf-8')
new_bytes = new.encode('utf-8')
if before.count(old_bytes) != 1:
    raise ValueError('Original endpoint fragment not unique')
after = before.replace(old_bytes, new_bytes)
endpoint.write_bytes(after)
manifest['sources'][endpoint_name] = sha(after)
binary_name = 'BinaryCanonicalEndpoints.lean'
binary = stage / binary_name
binary_before = binary.read_bytes()
if sha(binary_before) != 'a283f12b321539cab9431cd77fdc4c0b15b053dd2e72adf5e6ee992da03f8ef8':
    raise ValueError('Unexpected original binary endpoint source')
binary_patches = [
    ('forbidden_binary_divisor.q2',
     """  have q2 : q≠2 := by intro eq; subst q; exact (by decide : ¬ 9∣2+1) nine
  exact forbidden_from_binary_seed prime q2 q53 nine""",
     """  have q2 : q≠2 := by
    intro eq
    have impossible : 9∣2+1 := by
      simpa only [eq] using nine
    exact (by decide : ¬ 9∣2+1) impossible
  exact forbidden_from_binary_seed prime q2 q53 nine"""),
    ('arbitrary_binary_gaps.ne53',
     """  obtain ⟨d,q,_,od,qp,shape,r53,nine,dvd⟩ := all i hi
  have ne53 : q≠53 := by intro eq; subst q; contradiction
  have om : Odd (a+s*(j+i)) := by""",
     """  obtain ⟨d,q,_,od,qp,shape,r53,nine,dvd⟩ := all i hi
  have ne53 : q≠53 := by
    intro eq
    have impossible : 53%53=2 := by
      simpa only [eq] using r53
    exact (by decide : 53%53≠2) impossible
  have om : Odd (a+s*(j+i)) := by"""),
]
binary_after = binary_before
binary_patch_receipts = []
for label, old_text, new_text in binary_patches:
    old_fragment = old_text.encode('utf-8')
    new_fragment = new_text.encode('utf-8')
    original_count = binary_before.count(old_fragment)
    if original_count != 1 or binary_after.count(old_fragment) != 1:
        raise ValueError('Original binary endpoint fragment not unique: '+label)
    binary_after = binary_after.replace(old_fragment, new_fragment, 1)
    binary_patch_receipts.append({
        'scope':label, 'original_occurrences':original_count,
        'original_fragment_sha256':sha(old_fragment),
        'derived_fragment_sha256':sha(new_fragment),
    })
binary.write_bytes(binary_after)
manifest['sources'][binary_name] = sha(binary_after)
# The first native rerun reached the exact-type audit and reported only 31
# unused proof-binder names. Rename those bound names, retaining every type,
# binder annotation, hypothesis and conclusion and the strict warning gate.
audit_name = 'CofactorExactTypeAudit.lean'
audit = stage / audit_name
audit_before = audit.read_bytes()
if sha(audit_before) != 'aab651403a684131ba22a69a8b8fed0a793dc33a8d13082102e57aa3c0c50984':
    raise ValueError('Unexpected original exact-type audit source')
audit_binder_counts = {
    'binary':1, 'h2':2, 'h9':1, 'hM':3, 'ha':2, 'hbin':1,
    'hq':2, 'hq53':1, 'hqshape':1, 'hres':1, 'hs':2, 'hshape':1,
    'hu':3, 'nine':1, 'od':1, 'om':2, 'prime':1, 'q53':1,
    'shape':1, 'uniq':3,
}
audit_text = audit_before.decode('utf-8')
for binder, expected_count in audit_binder_counts.items():
    pattern = r'(?<=\()'+re.escape(binder)+r'(?=\s*:)'
    if len(re.findall(r'\b'+re.escape(binder)+r'\b', audit_text)) != expected_count:
        raise ValueError('Unexpected exact-type audit binder use: '+binder)
    audit_text, count = re.subn(pattern, '_'+binder, audit_text)
    if count != expected_count:
        raise ValueError('Unexpected exact-type audit binder count: '+binder)
audit_after = audit_text.encode('utf-8')
audit.write_bytes(audit_after)
manifest['sources'][audit_name] = sha(audit_after)
lake = Path.cwd().resolve()
env = dict(os.environ)
paths = [str(Path(x).resolve()) for x in env['LEAN_PATH'].split(os.pathsep) if x]
env['LEAN_PATH'] = os.pathsep.join([str(stage),*paths])
receipt = {'source_commit':env.get('GITHUB_SHA'), 'original_sources':original_sources, 'sources':manifest['sources'], 'repair':{'run':48224873522,'module':endpoint_name,'original_sha256':sha(before),'derived_sha256':sha(after)}, 'repair_binary':{'run':48308029856,'harness_failure_run':48374278048,'module':binary_name,'original_sha256':sha(binary_before),'derived_sha256':sha(binary_after),'patches':binary_patch_receipts}, 'checks':[]}
receipt['repair_audit'] = {
    'module':audit_name, 'original_sha256':sha(audit_before),
    'derived_sha256':sha(audit_after), 'binder_renames':audit_binder_counts,
    'reason':'Rename unused bound proof names with an underscore; no type change or warning suppression.',
}
receipt['inputs'] = {
    'archive_sha256':sha(archive.read_bytes()),
    'manifest_sha256':sha((root/'compact-manifest.json').read_bytes()),
    'checker_sha256':sha(Path(__file__).read_bytes()),
}
receipt['complete'] = False
def run(cmd, cwd=stage):
    started=time.monotonic()
    result = subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True,encoding='utf-8')
    record = dict(argv=cmd,exit=result.returncode,stdout=result.stdout,stderr=result.stderr,seconds=round(time.monotonic()-started,3))
    receipt['checks'].append(record)
    (stage/'compact-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
    print(' '.join(cmd),str(result.returncode),flush=True)
    if result.stdout or result.stderr: print(result.stdout,result.stderr,flush=True)
    result.check_returncode()
    return result.stdout.strip()
if manifest['lean_commit'] not in run(['lean','--version']):
    raise ValueError('Wrong Lean release')
for folder,key in [(lake,'formal_commit'),(lake/'.lake/packages/mathlib','mathlib_commit')]:
    if run(['git','rev-parse','HEAD'],folder)!=manifest[key]:
        raise ValueError('Unexpected '+key)
for src in manifest['sources']:
    run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',src[:-5]+'.olean',src])
audited={}
for line in receipt['checks'][-1]['stdout'].splitlines():
    match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not match:
        raise ValueError('Unexpected named axiom output: '+line)
    axioms=set((match[2] or '').split(', '))-{''}
    if axioms-{'propext','Classical.choice','Quot.sound'}:
        raise ValueError(line)
    audited[match[1]]=sorted(axioms)
if set(audited)!=set(manifest['public_theorems']):
    raise ValueError('Missing named theorem audit')
receipt['axioms']=audited
for src in manifest['sources']:
    module=src[:-5].replace('/','.').replace('.1052','.«1052»')
    run(['leanchecker','--verbose',module])
for src, expected in manifest['sources'].items():
    if sha((stage/src).read_bytes()) != expected:
        raise ValueError('Compiled source changed: '+src)
receipt['objects'] = {
    src[:-5]+'.olean':sha((stage/(src[:-5]+'.olean')).read_bytes())
    for src in manifest['sources']
}
receipt['complete'] = True
(stage/'compact-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
