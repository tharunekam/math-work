"""Build actual Lean subtree objects and combine them into each precise 4,096-policy theorem."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
import re
import shutil
from pathlib import Path
import subprocess
import time
from build_ray_policy_shards import emit


def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def verify(lean,out,imports,pivots,jobs,depth,chunk,
           expected_guard='8e4130e37fed59dfbff6c930ab4e19094160760cfda8183fa8d8f4d5cf8e5102', env_base=None):
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    guard=imports/'C00PrimitiveGuard.olean';kernel=imports/'RayPolicyKernel.olean'
    assert digest(guard)==expected_guard
    sources=Path(__file__).resolve().parent
    kernel_src=digest(sources/'RayPolicyKernel.lean')
    bind={'compiler':version,'kernel_source':kernel_src,'kernel_object':digest(kernel),'primitive_guard_object':digest(guard)}
    env={**(os.environ if env_base is None else env_base),'LEAN_PATH':os.pathsep.join([str(out),str(imports)])}
    out.mkdir(parents=True,exist_ok=True)
    def one(name):
        source=out/(name+'.lean'); obj=out/(name+'.olean'); log=out/(name+'.log')
        record=out/(name+'.json')
        before=digest(source)
        dependencies = {}
        for imp in re.findall(r'^import (\w+)$', source.read_text(), re.M):
            obj_file = next((d / (imp + '.olean') for d in [out, imports]
                             if (d / (imp + '.olean')).is_file()), None)
            if obj_file is None:
                raise RuntimeError(f'{name}: missing original import {imp}')
            dependencies[imp] = digest(obj_file)
        if record.exists() and obj.exists() and log.exists():
            old=json.loads(record.read_bytes())
            old_imports = old.get('dependency_objects')
            if old_imports is None and set(dependencies) == {'RayPolicyKernel'}:
                old_imports = {'RayPolicyKernel': old['binding']['kernel_object']}
            if (old_imports == dependencies and old['binding']==bind and old['source_sha256']==before and old['object_sha256']==digest(obj)
                and old['log_sha256']==digest(log) and old['native_exit']==0):
                return old
        cmd=[lean,'-j1','-DautoImplicit=false','-o',obj.name,source.name]
        started=time.monotonic()
        with log.open('wb') as f:
            result=subprocess.run(cmd,cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT)
        elapsed=round(time.monotonic()-started,3)
        if result.returncode:
            raise RuntimeError(f'{name} exit {result.returncode}: '+log.read_text()[-700:])
        assert digest(source)==before and 'sorryAx' not in log.read_text() and 'error:' not in log.read_text()
        receipt={'binding':bind,'dependency_objects':dependencies,'command':cmd,'source_sha256':before,'log_sha256':digest(log),
                 'object_sha256':digest(obj),'native_exit':0,'seconds':elapsed}
        record.write_text(json.dumps(receipt,sort_keys=True)+'\n')
        return receipt
    shutil.copyfile(sources / 'RayPolicySteps.lean', out / 'RayPolicySteps.lean')
    steps = one('RayPolicySteps')
    for pivot in pivots:
        modules=emit(pivot,out,depth=depth,chunk=chunk)
        root_name = modules[-1]
        for marker in ('S', 'G'):
            level = [name for name in modules[:-1] if name.startswith(root_name + marker)]
            with ThreadPoolExecutor(max_workers=jobs) as executor:
                for _ in executor.map(one, level):
                    pass
        root=modules[-1]
        summary=one(root)
        line=f"'VegaRayPolicies.pivot{pivot}' does not depend on any axioms"
        assert line in (out/(root+'.log')).read_text()
        all_records={n:json.loads((out/(n+'.json')).read_bytes()) for n in modules}
        report={'pivot':pivot,'certified_policy_count':4096,'theorem':'VegaRayPolicies.pivot'+str(pivot),
                'axioms':[],'native_exit':0,'binding':bind,'step_object':steps['object_sha256'],'object_sha256':summary['object_sha256'],'modules':all_records}
        (out/(root+'-accepted.json')).write_text(json.dumps(report,indent=2)+'\n')
        print('NATIVE_ACCEPTED',pivot,summary['object_sha256'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lean');p.add_argument('output',type=Path);p.add_argument('imports',type=Path)
    p.add_argument('--pivot',type=int,action='append');p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--depth',type=int,default=4);p.add_argument('--chunk',type=int,default=16)
    a=p.parse_args()
    verify(a.lean,a.output.resolve(),a.imports.resolve(),a.pivot or list(range(13)),a.jobs,a.depth,a.chunk)
