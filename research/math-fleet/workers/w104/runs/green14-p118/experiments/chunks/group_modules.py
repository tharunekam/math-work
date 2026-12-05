"""Check each group as a separate Lean module, then check their joint theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

def check(input_file, build, lean, memory):
    started = time.monotonic()
    lean = str(lean.resolve())
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if '4.33.1' not in version or '819816b2' not in version: raise ValueError('wrong Lean toolchain')
    build = build.resolve()
    whole = input_file.read_text()
    name = input_file.stem
    lines = whole.splitlines()
    namespace = next(l for l in lines if l.startswith('namespace '))
    finish = namespace.replace('namespace ', 'end ',1)
    options = [l for l in lines if l.startswith('set_option ')]
    pins = next(l for l in lines if l.startswith('def pins :'))
    base = name+'Pins'
    done = []
    def verify(module, imports, declarations):
        text='\n'.join([*('import '+m for m in imports),namespace,*options,*declarations,finish])+'\n'
        (build/(module+'.lean')).write_text(text)
        command=[lean,'-M',str(memory),'-j1','-o',module+'.olean',module+'.lean']
        start=time.monotonic()
        with (build/(module+'.log')).open('w') as log:
            result=subprocess.run(command,cwd=build,env={**os.environ,'LEAN_PATH':str(build)},
                                  stdout=log,stderr=subprocess.STDOUT)
        output=(build/(module+'.log')).read_text()
        row={'module':module,'source_sha256':hashlib.sha256(text.encode()).hexdigest(),
             'exit':result.returncode,'wall_seconds':round(time.monotonic()-start,3),'output':output}
        done.append(row)
        if result.returncode or 'sorryAx' in output: raise RuntimeError(json.dumps(row))
    verify(base,['SplitPins'],[pins])
    joins=[]
    imports=[]
    number=0
    for i,line in enumerate(lines):
        if line.startswith('private def '):
            group=name+'P'+str(number)
            verify(group,[base],lines[i:i+3])
            number += 1
            imports.append(group)
        elif line.startswith('theorem ') and ' := splitPins ' in line: joins.append(line)
        elif line.startswith('#print axioms '): joins.append(line)
    if not imports:raise ValueError('no terminal groups')
    verify(name+'Join',imports,joins)
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    report={'source_module':name,'source_sha256':hashlib.sha256(whole.encode()).hexdigest(),
            'version':version,'checked_modules':done,'exit':0,'wall_seconds':round(time.monotonic()-started,3),
            'process_cpu_seconds':round(usage.ru_utime+usage.ru_stime,3),'peak_kib':usage.ru_maxrss}
    (build/(name+'.modular.json')).write_text(json.dumps(report,indent=2)+'\n')
    return report

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path)
    ap.add_argument('--build',type=Path,required=True)
    ap.add_argument('--lean',type=Path,required=True)
    ap.add_argument('--memory-mb',type=int,default=1100)
    a=ap.parse_args();r=check(a.source,a.build,a.lean,a.memory_mb)
    print(r['source_module'],len(r['checked_modules']),r['process_cpu_seconds'],r['checked_modules'][-1]['output'],flush=True)
