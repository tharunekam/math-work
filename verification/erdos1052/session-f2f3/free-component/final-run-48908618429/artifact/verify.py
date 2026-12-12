#!/usr/bin/env python3
"""Genuine canonical-R1 physical-component replay, with a separate development phase."""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(data): return hashlib.sha256(data).hexdigest()
def utc(): return dt.datetime.now(dt.timezone.utc).isoformat()
def write_json(path, obj): path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + '\n')
def git(repo, *args): return subprocess.check_output(['git','-C',str(repo),*args])
def without_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith('/-',i): depth,i=depth+1,i+2
            elif text.startswith('-/',i): depth,i=depth-1,i+2
            else: i+=1
        elif text.startswith('/-',i): depth,i=1,i+2
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else: out.append(text[i]);i+=1
    if depth: raise ValueError('unterminated source comment')
    return ''.join(out)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--workspace',type=Path,default=Path.cwd());args=ap.parse_args()
    root=args.workspace.resolve();sources=root/'sources';canonical=root/'canonical';formal=root/'formal'
    out=root/'results';out.mkdir(exist_ok=True);stage=root/'stage-free-component-f2f3';stage.mkdir()
    logs=out/'logs';logs.mkdir(exist_ok=True);saved=out/'sources';saved.mkdir(exist_ok=True)
    launch=json.loads((HERE/'launch.json').read_text());manifest_raw=(HERE/'manifest.json').read_bytes();manifest=json.loads(manifest_raw)
    if launch['manifest_sha256']!=sha(manifest_raw): raise ValueError('launch manifest hash mismatch')
    if launch['phase']!=manifest['phase'] or launch['source_commit']!=manifest['source_commit']: raise ValueError('launch/input mismatch')
    if launch['phase'] not in ['development','final']: raise ValueError('unknown phase')
    phase=launch['phase'];pins=manifest['pins'];env=dict(os.environ)
    receipt={'session':pins['session'],'phase':phase,'status':'RUNNING','stock_verdict':None,
             'scope':'Actual unitary free-component research constructor; no registered-target acceptance.',
             'started_utc':utc(),'launch_commit':os.environ.get('GITHUB_SHA'),'source_commit':manifest['source_commit'],
             'run_id':os.environ.get('GITHUB_RUN_ID'),'run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),'platform':sys.platform,
             'manifest_sha256':sha(manifest_raw),'driver_sha256':sha(Path(__file__).read_bytes()),
             'commands':[],'sources':{},'objects':{},'axioms':{},'source_policy':{'canonical':'full unchanged source, inherited warnings recorded','original_dependencies':'full unchanged source, inherited warnings recorded','owned':'final compilation synchronous and warnings fatal'},
             'kernel_policy':'Fresh leanchecker processes replay the selected fresh modules over genuine pinned Mathlib/FC imports; not an external kernel.'}
    for filename in ['launch.json','manifest.json','dependencies.json','verify.py','inventory.py']:
        shutil.copyfile(HERE/filename,out/filename)
    def save():write_json(out/'receipt.json',receipt)
    def run(label,argv,cwd=stage,timeout=2400,strict_empty=False,require_success=True):
        started=time.monotonic();stdout=logs/(label+'.stdout');stderr=logs/(label+'.stderr')
        record={'label':label,'argv':[str(x) for x in argv],'cwd':str(cwd),'LEAN_PATH':env.get('LEAN_PATH'),'started_utc':utc(),'exit_code':None};receipt['commands'].append(record);save()
        try:
            with stdout.open('wb') as so,stderr.open('wb') as se:
                proc=subprocess.run(record['argv'],cwd=cwd,env=env,stdout=so,stderr=se,timeout=timeout)
            record['exit_code']=proc.returncode
        except subprocess.TimeoutExpired:
            record['exit_code']='TIMEOUT'
        finally:
            record['duration_seconds']=round(time.monotonic()-started,6)
            for kind,path in [('stdout',stdout),('stderr',stderr)]:
                data=path.read_bytes();record[kind]={'path':str(path.relative_to(out)),'bytes':len(data),'sha256':sha(data)}
            save()
        ok=record['exit_code']==0 and (not strict_empty or (not stdout.stat().st_size and not stderr.stat().st_size))
        print(f'{label}: exit={record["exit_code"]} stdout={stdout.stat().st_size} stderr={stderr.stat().st_size}',flush=True)
        if not ok and require_success:
            print(stdout.read_text(errors='replace')[-16000:]+stderr.read_text(errors='replace')[-4000:],flush=True)
            raise RuntimeError(label+' failed')
        return ok,stdout.read_text(errors='replace')
    def keep_objects(module):
        path=Path(*module.split('.'));objects=[]
        for file in sorted((stage/path.parent).glob(path.name+'.olean*')):
            relative=file.relative_to(stage);dest=out/'objects'/relative;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(file,dest)
            objects.append({'path':str(relative),'bytes':file.stat().st_size,'sha256':sha(file.read_bytes())})
        if not any(x['path']==str(path.with_suffix('.olean')) for x in objects):raise ValueError('missing new object '+module)
        receipt['objects'][module]=objects;save()
    try:
        if git(sources,'rev-parse','HEAD').decode().strip()!=manifest['source_commit']:raise ValueError('source checkout identity')
        if git(canonical,'rev-parse','HEAD').decode().strip()!=pins['canonical_commit']:raise ValueError('canonical checkout identity')
        if git(formal,'rev-parse','HEAD').decode().strip()!=pins['formal_commit']:raise ValueError('FormalConjectures checkout identity')
        if sha((HERE/'dependencies.json').read_bytes())!=manifest['dependencies_manifest_sha256']:raise ValueError('dependency manifest changed')
        catalog=json.loads((canonical/'data/catalog.json').read_text());assert catalog['meta']['upstreamCommit']==pins['formal_commit']
        if (formal/'lean-toolchain').read_text().strip()!=pins['lean_toolchain']:raise ValueError('toolchain file mismatch')
        _,version=run('lean-version',['lean','--version'],formal,60)
        if version.strip()!=pins['lean_version']:raise ValueError('compiler version mismatch')
        receipt['lean_version']=version.strip();receipt['canonical_catalog_sha256']=sha((canonical/'data/catalog.json').read_bytes())
        package_manifest=json.loads((formal/'lake-manifest.json').read_text())
        packages={p['name']:p['rev'] for p in package_manifest['packages'] if p['type']=='git'}
        if packages!=pins['lake_packages']:raise ValueError('full package manifest mismatch')
        for name,revision in packages.items():
            if git(formal/'.lake/packages'/name,'rev-parse','HEAD').decode().strip()!=revision:raise ValueError('package checkout '+name)
        receipt['packages']=packages
        r1=(canonical/pins['canonical_source']).read_bytes()
        if sha(r1)!=pins['canonical_sha256']:raise ValueError('canonical R1 source hash mismatch')
        if hashlib.sha1(b'blob '+str(len(r1)).encode()+b'\0'+r1).hexdigest()!=pins['canonical_git_blob']:raise ValueError('canonical R1 blob mismatch')
        (stage/'CanonicalR1.lean').write_bytes(r1);(saved/'CanonicalR1.lean').write_bytes(r1)
        receipt['sources']['CanonicalR1']={'path':pins['canonical_source'],'sha256':sha(r1),'bytes':len(r1),'policy':'unchanged canonical source'}
        known={m['module'] for m in manifest['modules']}|{'CanonicalR1','Init','Std'};snapshot={}
        for item in manifest['modules']:
            raw=(sources/item['path']).read_bytes()
            if sha(raw)!=item['sha256'] or len(raw)!=item['bytes']:raise ValueError('source changed '+item['path'])
            blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
            if blob!=item['git_blob']:raise ValueError('source blob mismatch '+item['path'])
            if not item['owned'] and item.get('original_commit'):
                # Full provenance is pinned in dependencies.json/inventory, and the candidate bytes must agree.
                locked=next((m for m in json.loads((HERE/'dependencies.json').read_text())['dependencies'] if m['module']==item['module']),None)
                if locked and locked['sha256']!=item['sha256']:raise ValueError('original dependency drift')
            code=without_comments(raw.decode())
            if re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',code):raise ValueError('forbidden source token '+item['path'])
            imports=[x for line in code.splitlines() if (m:=re.match(r'^\s*import\s+(.+)$',line)) for x in m[1].split()]
            if any(x not in known and x!='Mathlib' and not x.startswith('Mathlib.') for x in imports):raise ValueError('unreviewed import '+item['path'])
            if imports != item['imports']:raise ValueError('import inventory mismatch '+item['path'])
            rel=Path(*item['module'].split('.')).with_suffix('.lean');dest=stage/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
            dest=saved/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw);snapshot[item['path']]=raw;receipt['sources'][item['module']]=item
        save()
        # Build the actual numeric FC target; never create a replacement problem module.
        run('build-formal',['lake','build','+FormalConjectures.ErdosProblems.«1052»:olean'],formal,2400)
        run('no-build-formal',['lake','--no-build','--no-cache','build','+FormalConjectures.ErdosProblems.«1052»:olean'],formal,300)
        probe='import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))'
        _,path=run('formal-path',['lake','env',sys.executable,'-c',probe],formal,60)
        absolute=path.strip().split(os.pathsep)
        if not absolute or not all(Path(p).is_absolute() for p in absolute):raise ValueError('nonabsolute Lake search path')
        env['LEAN_PATH']=os.pathsep.join([str(stage),*absolute]);env['LEAN_NUM_THREADS']='1';receipt['LEAN_PATH']=env['LEAN_PATH']
        inherited=['lean','-j1','-DElab.async=false'];strict=inherited+['-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        run('compile-CanonicalR1',inherited+['-o','CanonicalR1.olean','CanonicalR1.lean']);keep_objects('CanonicalR1')
        failed=[];skipped=[]
        for item in manifest['modules']:
            name=item['module'];rel=Path(*name.split('.'))
            if any(x in failed or x in skipped for x in item['imports']):
                skipped.append(name);continue
            flags=strict if item['owned'] else inherited
            ok,_=run('compile-'+name,flags+['-o',rel.with_suffix('.olean'),rel.with_suffix('.lean')],require_success=(phase=='final'),strict_empty=item['owned'])
            if ok:keep_objects(name)
            else:failed.append(name)
        if phase=='development':
            receipt.update(status='DEVELOPMENT_COMPILE_PASSED_ONLY' if not failed else 'DEVELOPMENT_COMPILE_FAILED',failed_modules=failed,skipped_modules=skipped,final_gate=False)
        else:
            if set(manifest['roots']) != {'lemmas.FreeComponentF2f3.'+n for n in ['Component','Supply','Ambient','Assembly']}:raise ValueError('final gate requires all four physical modules')
            if not manifest.get('signature_sha256'):raise ValueError('final gate requires reviewed expected types')
            signatures=(HERE/'Signatures.lean').read_bytes()
            if sha(signatures)!=manifest['signature_sha256']:raise ValueError('expected types changed')
            expected_theorems={n for m in manifest['modules'] if m['owned'] for n in m['public_theorems']}
            if set(manifest['signature_targets'])!=expected_theorems:raise ValueError('signature target inventory incomplete')
            signature_code=without_comments(signatures.decode())
            if re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',signature_code):raise ValueError('forbidden mechanism in expected types')
            if len(re.findall(r'^(?:noncomputable\s+)?example\b',signature_code,re.M)) < len(expected_theorems):raise ValueError('one explicit expected-type example per public theorem is required')
            for name in expected_theorems:
                if not re.search(r'(?<![\w.])'+re.escape(name)+r'(?![\w.])',signature_code):raise ValueError('missing fully qualified signature reference '+name)
            (stage/'Signatures.lean').write_bytes(signatures);(saved/'Signatures.lean').write_bytes(signatures)
            run('compile-Signatures',strict+['-o','Signatures.olean','Signatures.lean'],strict_empty=True);keep_objects('Signatures')
            for name in ['CanonicalR1',*[m['module'] for m in manifest['modules']],'Signatures']:
                _,stdout=run('kernel-'+name,['leanchecker','-v',name],timeout=1200)
                if stdout!='replaying '+name+'\n':raise ValueError('unexpected kernel replay output '+name)
            names=[n for m in manifest['modules'] if m['owned'] for n in m['audited_declarations']]
            if len(names)!=len(set(names)):raise ValueError('duplicate audited declaration')
            audit=''.join('import '+m+'\n' for m in manifest['roots'])+'\n/-! Allowed-axiom audit for the physical-component packet. -/\n'+''.join('#print axioms '+n+'\n' for n in names)
            (stage/'Axioms.lean').write_text(audit);(saved/'Axioms.lean').write_text(audit)
            _,stdout=run('axioms',strict+['Axioms.lean'])
            pattern=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.S);found={}
            for match in pattern.finditer(stdout):
                name,values=match.groups();values=[x.strip() for x in (values or '').split(',') if x.strip()]
                if name in found or not set(values)<=ALLOWED:raise ValueError('unexpected or unapproved axiom '+name)
                found[name]=values
            if set(found)!=set(names) or pattern.sub('',stdout).strip():raise ValueError('missing/extra axiom reports')
            receipt['axioms']=found;receipt.update(status='VERIFIED_PHYSICAL_COMPONENT_RESEARCH',final_gate=True)
        for rel,raw in snapshot.items():
            if (sources/rel).read_bytes()!=raw:raise ValueError('source changed during verification')
        receipt['sources_stable_at_end']=True
    except Exception as exc:
        receipt['status']='FAILED';receipt['failure']=repr(exc);print(repr(exc),file=sys.stderr,flush=True)
    finally:
        receipt['finished_utc']=utc();save()
    print(json.dumps({'status':receipt['status'],'phase':phase,'stock_verdict':None}),flush=True)
    return 0 if receipt['status'] in ['DEVELOPMENT_COMPILE_PASSED_ONLY','VERIFIED_PHYSICAL_COMPONENT_RESEARCH'] else 1

if __name__=='__main__':raise SystemExit(main())
