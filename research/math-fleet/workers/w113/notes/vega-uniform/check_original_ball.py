"""Compile the continuous C00 subcase and bind it to the authenticated original OMA graph."""
import importlib.util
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
             'Mathlib.Data.Fintype.Prod','Mathlib.Tactic.NormNum']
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
    resolved=[str((target/p).resolve()) for p in extra.split(':') if p]
    env['LEAN_PATH']=env['LEAN_PATH']+':'+':'.join(resolved)
    return missing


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
    env=f.restore_runtime(it)
    assert f.sha(FORMAL/'H1Bridge.lean')=='779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'
    extra=complete_cache(env)
    results = {}
    failures = {}
    for entry in req['modules']:
        name = entry['module']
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
        f.record('modules.json', results)
        if failures:
            f.record('diagnostics.json', failures)
    if failures:
        raise RuntimeError('Native diagnostics for ' + ', '.join(failures))
    f.record('accepted-original.json',{'native_exit':0,'worker_commit':os.environ['GITHUB_SHA'],
             'formal':BASE,'mathlib':MATHLIB,'runtime_artifact':f.COMMON,'original_bridge':f.BRIDGE,
             'supplemental_mathlib_imports':extra,'source_bound':True,'radius':'2/25',
             'inner_radius':'1/13','inner_unordered_bound':'1/52','theorem':
             'VegaFourBall.original_uniform_ball','modules':results})


if __name__=='__main__':
    main()
