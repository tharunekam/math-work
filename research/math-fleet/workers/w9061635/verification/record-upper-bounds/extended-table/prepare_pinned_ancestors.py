"""Build the registered A059958 dependency closure with the stock library settings."""
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path.cwd()
FORMAL, CANONICAL, EXPORT = (ROOT / directory for directory in ('formal', 'canonical', 'results'))
PINS = {
    'upstream':os.environ['CANONICAL_PIN'],
    'formal':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib':'0df444a360eaa60ab8c11dca51a86af692955474',
}
FILES = [
    ('statements/oeis-a059958.lean','OMAStatements.S_oeis_a059958','fe4e716a04fa26f262fb30eaf81328526fa26b8f'),
    ('reductions/oeis-a059958.R1.lean','OMAReductions.R_oeis_a059958_R1','8efcf8bcbf8b14ce590069f834e99af796798c4d'),
    ('reductions/oeis-a059958.R1.H2.R1.lean','OMAReductions.R_oeis_a059958_R1_H2_R1','b8d508954554bbba9d39d0d481867810149f8d3b'),
]
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(cmd,cwd):
    return subprocess.check_output(cmd,cwd=cwd,text=True,encoding='utf-8').strip()
def main():
    if not re.fullmatch(r'[0-9a-f]{40}', PINS['upstream']):
        raise ValueError('the canonical source pin must be an exact Git commit')
    EXPORT.mkdir(exist_ok=True)
    for directory,pin in [(CANONICAL,PINS['upstream']), (FORMAL,PINS['formal']),(FORMAL/'.lake/packages/mathlib',PINS['mathlib'])]:
        observed = run(['git','rev-parse','HEAD'],directory)
        if observed != pin:
            raise ValueError(f'{directory}: expected {pin}, observed {observed}')
    version=run(['lean','--version'],FORMAL)
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    lake=FORMAL/'lakefile.toml'
    with lake.open('a',encoding='utf-8') as f:
        for lib in ('OMAStatements','OMAReductions'):
            f.write('\n[[lean_lib]]\nname = "'+lib+'"\nglobs = ["'+lib+'.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    sources=[]
    for filename,module,blob in FILES:
        source=CANONICAL/filename
        data=source.read_bytes()
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==blob
        relative=Path(*module.split('.')).with_suffix('.lean')
        for directory in (FORMAL,EXPORT/'sources'):
            target=directory/relative
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,target)
        sources.append({'module':module,'upstream':filename,'git_blob':blob,'sha256':digest(source)})
    cmd=['lake','build',FILES[-1][1]]
    start=time.monotonic()
    p=subprocess.run(cmd,cwd=FORMAL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (EXPORT/'closure-build.log').write_bytes(p.stdout)
    print(p.stdout.decode('utf-8',errors='replace')[-4000:],flush=True)
    if p.returncode: sys.exit(p.returncode)
    kernel=FORMAL/'.lake/build/lib/lean'
    objects=[]
    for _,mod,_ in FILES:
        relative=Path(*mod.split('.'))
        assert (kernel/relative.with_suffix('.olean')).is_file()
        for item in sorted((kernel/relative.parent).glob(relative.name+'.*')):
            dest=EXPORT/'modules'/item.relative_to(kernel)
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(item,dest)
            objects.append({'path':dest.relative_to(EXPORT).as_posix(),'sha256':digest(dest),'bytes':dest.stat().st_size})
    name='OMA.R_oeis_a059958_R1_H2_R1.H2'
    probe=FORMAL/'A059958ImportProbe.lean'
    probe.write_bytes(('import '+FILES[-1][1]+'\n#check '+name+'\n#print '+name+'\n#print axioms '+name+'\n').encode())
    probe_cmd=['lake','env','lean',probe.name]
    q=subprocess.run(probe_cmd,cwd=FORMAL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (EXPORT/'registered-proposition.log').write_bytes(q.stdout)
    shutil.copyfile(probe,EXPORT/probe.name)
    log=q.stdout.decode('utf-8',errors='replace')
    print(log,flush=True)
    assert q.returncode==0 and name in log
    receipt=dict(pins=PINS,lean=version,source_files=sources,compiled_objects=objects,build_command=cmd,probe_command=probe_cmd,
                 build_exit=p.returncode,probe_exit=q.returncode,seconds=round(time.monotonic()-start,3),target=name,
                 scope='Canonical imports and proposition. The child proof is checked separately.')
    (EXPORT/'closure.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__':
    main()
