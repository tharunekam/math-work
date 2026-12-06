"""Verify the closed radius-2/25 ball on the original Vega graph and retain its native evidence."""
import importlib.util
import hashlib
import zipfile
import json
import os
import re
from pathlib import Path
import shutil
import subprocess


ROOT=Path(os.environ['GITHUB_WORKSPACE'])
WORKER=Path('research/math-fleet/workers/w113')
SOURCE=ROOT/'control'/WORKER
HERE=SOURCE/'notes/vega-uniform'
OUT=ROOT/'ball-verdict'
FORMAL=ROOT/'formal'
BASE='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'


def module(name,path):
    s=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def complete_cache(env):
    imports=['Mathlib.LinearAlgebra.BilinearMap','Mathlib.Algebra.Module.Pi',
             'Mathlib.Algebra.BigOperators.Pi','Mathlib.Algebra.BigOperators.Fin',
             'Mathlib.Data.Fintype.Prod','Mathlib.Tactic.NormNum','Mathlib.Tactic.FinCases']
    roots=[Path(p) if Path(p).is_absolute() else FORMAL/p for p in env['LEAN_PATH'].split(':') if p]
    missing=[n for n in imports if not any((r/(n.replace('.','/')+'.olean')).is_file() for r in roots)]
    if not missing:
        return []
    target=ROOT/'supplemental-mathlib'
    target.mkdir()
    for cmd in (['git','init','--quiet'],['git','fetch','--quiet','--no-tags','--depth=1',
            'https://github.com/leanprover-community/mathlib4.git',MATHLIB],
            ['git','checkout','--quiet','--detach','FETCH_HEAD']):
        subprocess.run(cmd,cwd=target,check=True)
    actual=subprocess.check_output(['git','rev-parse','HEAD'],cwd=target,text=True).strip()
    assert actual==MATHLIB
    subprocess.run(['lake','exe','cache','get',*missing],cwd=target,check=True)
    extra=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=target,text=True).strip()
    for piece in extra.split(':'):
        if not piece: continue
        space=(target/piece).resolve()
        if not space.is_dir(): continue
        for namespace in space.iterdir():
            if not namespace.is_dir(): continue
            first=next((r/namespace.name for r in roots if (r/namespace.name).is_dir()),None)
            if first is None: continue
            for obj in namespace.rglob('*'):
                if obj.is_file():
                    dest=first/obj.relative_to(namespace)
                    if not dest.exists():
                        dest.parent.mkdir(parents=True,exist_ok=True)
                        dest.symlink_to(obj)
        env['LEAN_PATH']+=':'+str(space)
    return missing



def read_partial(it,f,proof,entries,received):
    """Only restore complete module objects bound to their original source, command and axiom report."""
    run=it.api('/actions/runs/'+str(proof['run']))
    assert (run['head_branch'],run['head_sha'],run['status'],run['conclusion'],run['path'])==(
        'research/math-fleet/w113',proof['head'],'completed',proof['conclusion'],proof['workflow'])
    art=it.api('/actions/artifacts/'+str(proof['artifact']))
    assert art['workflow_run']['id']==run['id'] and art['workflow_run']['head_sha']==proof['head']
    assert (art['size_in_bytes'],art['digest'],art['name'])==(
        proof['bytes'],'sha256:'+proof['sha256'],proof['name'])
    retained=proof.get('registered')
    if retained:
        packet=SOURCE/retained['archive']
        receipt=SOURCE/retained['receipt']
        assert packet.is_file() and receipt.is_file() and f.sha(receipt)==retained['receipt_sha256']
        def git_blob(path):
            result=subprocess.check_output(['git','hash-object',str(path)],cwd=ROOT/'control',text=True)
            return result.strip()
        assert git_blob(packet)==retained['archive_blob'] and git_blob(receipt)==retained['receipt_blob']
        registration=json.loads(receipt.read_bytes())
        bound=registration['source']
        assert (bound['run'],bound['head'],bound['artifact'],bound['sha256'])==(
            run['id'],run['head_sha'],art['id'],proof['sha256'])
        assert registration['native_status']=='partial'
    else:
        assert not art['expired']
        packet=OUT/(str(run['id'])+'-original.zip')
        it.get_zip(art,packet)
    assert packet.stat().st_size==proof['bytes'] and f.sha(packet)==proof['sha256']
    with zipfile.ZipFile(packet) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        if proof.get('diagnostics'):
            failure=json.loads(z.read('diagnostics.json'))
            (OUT/(str(run['id'])+'-diagnostics.json')).write_bytes(z.read('diagnostics.json'))
            assert sorted(failure)==sorted(proof['diagnostics'])
        for n in proof['reuse']:
            row=entries[n]
            data=[z.read(n+suffix) for suffix in ('.lean','.olean','.log','.json')]
            source,obj,log,meta=data
            expected=json.loads(meta)
            if retained:
                assert expected==registration['accepted'][n]
            assert source==(SOURCE/row['source']).read_bytes()
            assert hashlib.sha256(source).hexdigest()==expected['source_sha256']==row['sha256']
            assert hashlib.sha256(obj).hexdigest()==expected['olean_sha256']
            assert hashlib.sha256(log).hexdigest()==expected['stdout_sha256']
            assert expected['exit']==0 and expected['command']==[
                'lean','-j1','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
            text=log.decode()
            assert set(expected['axioms'])==set(row['theorems']) and 'sorryAx' not in text
            for t in row['theorems']:
                match=re.search(re.escape(t)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S)
                assert match, t
                axs=sorted(a.strip() for a in (match[1] or '').split(',') if a.strip())
                assert axs==sorted(expected['axioms'][t]) and set(axs)<={'propext','Quot.sound','Classical.choice'}
            if n in received:
                assert expected==received[n]
                continue
            for d,suffix in zip(data,('.lean','.olean','.log','.json')):
                (OUT/(n+suffix)).write_bytes(d)
                if suffix in ('.lean','.olean'):(FORMAL/(n+suffix)).write_bytes(d)
            received[n]=expected


def main():
    OUT.mkdir()
    req=json.loads((HERE/'original-ball-request.json').read_bytes())
    f=module('original_runtime',ROOT/'evidence'/WORKER/'notes/vega-deletions/frontier/check_frontier.py')
    it=module('original_region_reader',ROOT/'evidence'/WORKER/'release/final/integrated.py')
    f.OUT=OUT
    assert f.sha(Path(it.__file__))=='125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    assert req['formal']==BASE and req['mathlib']==MATHLIB
    assert req['scope']=='closed L1 radius 2/25, registered Vega13'
    for entry in req['modules']:
        source=SOURCE/entry['source']
        assert source.is_file() and source.name==entry['module']+'.lean' and f.sha(source)==entry['sha256'],entry
    elementary=HERE/'coordinate-transfers'
    actual=json.loads(subprocess.check_output(['node',str(elementary/'replay.mjs')],text=True))
    expected=json.loads((elementary/'exact-arithmetic.json').read_bytes())
    assert actual==expected
    f.record('elementary-exact-arithmetic.json',actual)
    loader_path=SOURCE/'checks/native-runtime-preservation/restore_verified_runtime.py'
    assert f.sha(loader_path)=='ada8b001dcb0a9ec00e4f39b109b3f9818fc7506b121ee7da47334d5b6ad87de'
    loader=module('retained_original_runtime',loader_path)
    env=loader.restore_verified_runtime(f,it)
    runtime=json.loads((OUT/'runtime.json').read_bytes())
    assert runtime['zip']==15933753073 and runtime['sha256']=='d2bb5834413013e29001e69429c475f711c2324305cb26e04ce55ed968d21b11'
    assert f.sha(FORMAL/'H1Bridge.lean')=='779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'
    extra=complete_cache(env)
    results = {}
    entries={r['module']:r for r in req['modules']}
    for proof in req['native_inputs']:
        read_partial(it,f,proof,entries,results)
    f.record('reused-inputs.json',{'inputs':req['native_inputs'],'modules':sorted(results)})
    failures = {}
    for entry in req['modules']:
        name = entry['module']
        if name in results:continue
        source = SOURCE / entry['source']
        imports = re.findall(r'^import\s+(\S+)\s*$', source.read_text(), re.M)
        failed_imports = [dep for dep in imports if dep in failures]
        if failed_imports:
            failures[name] = {'failed_imports': failed_imports}
        else:
            shutil.copyfile(source, FORMAL / (name + '.lean'))
            try:
                results[name] = f.compile_module(env, name, entry['theorems'])
                shutil.copyfile(FORMAL / (name + '.olean'), OUT / (name + '.olean'))
            except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
                failures[name] = {'error': str(error)}
                print('DIRECT_NATIVE_DIAGNOSTIC',name,str(error),flush=True)
                log=OUT/(name+'.log')
                if log.exists():
                    print(log.read_text(),flush=True)
        f.record('modules.json', results)
        if failures:
            f.record('diagnostics.json', failures)
    if 'SingleTransferReal' in results:
        f.record('accepted-elementary.json',{'native_exit':0,'module':results['SingleTransferReal'],
            'theorems':['VegaSingleTransfer.original_elementary_half','VegaSingleTransfer.original_elementary_tube'],
            'worker_commit':os.environ['GITHUB_SHA'],'native_inputs':req['native_inputs']})
    if failures:
        raise RuntimeError('Native diagnostics for ' + ', '.join(failures))
    f.record('accepted-original.json',{'native_exit':0,'worker_commit':os.environ['GITHUB_SHA'],
             'formal':BASE,'mathlib':MATHLIB,'runtime_artifact':runtime['zip'],'runtime_sha256':runtime['sha256'],'runtime_archive_provenance':runtime['archive_provenance'],'original_bridge':f.BRIDGE,
             'supplemental_mathlib_imports':extra,'source_bound':True,'radius':'2/25',
             'inner_radius':'1/13','inner_unordered_bound':'1/52','theorem':
             'VegaFourBall.original_uniform_ball','modules':results})


if __name__=='__main__':
    main()
