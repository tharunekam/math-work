from pathlib import Path
import hashlib, json, subprocess
import os
import runpy
import sys
import time


def git(repo,*args):
    return subprocess.check_output(['git','-C',repo,*args],text=True).strip()
formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert git('formal','rev-parse','HEAD')==formal
assert Path('formal/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
Path('results').mkdir(exist_ok=True)
loader_rel='research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py'
loader_path=Path('native-loader')/loader_rel
raw=loader_path.read_bytes()
assert git('native-loader','rev-parse','HEAD')=='4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf'
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='8c0b8fb00eb8392100d37c716d3695d96b1bbb6f'
loader=runpy.run_path(str(loader_path))
loader['TEMP'].mkdir(exist_ok=True)
lean=loader['toolchain']()
os.environ['PATH']=str(lean.parent)+os.pathsep+os.environ['PATH']
version=subprocess.check_output([str(lean),'--version'],text=True,encoding='utf-8').strip()
assert 'version 4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
Path('results/lean-version.txt').write_text(version+'\n',encoding='utf-8')
with Path('results/cache.log').open('ab') as f:
    for attempt in range(3):
        checked=subprocess.run([str(lean.parent/'lake.exe'),'exe','cache','get'],cwd='formal',stdout=f,stderr=subprocess.STDOUT)
        if checked.returncode==0:
            break
        if attempt==2:
            raise RuntimeError('could not restore pinned native cache')
        time.sleep(10)
pkgs=json.loads(Path('formal/lake-manifest.json').read_bytes())['packages']
for pkg in pkgs:
    if pkg['type']=='git':
        assert git('formal/.lake/packages/'+pkg['name'],'rev-parse','HEAD')==pkg['rev'],pkg['name']
assert git('formal/.lake/packages/mathlib','rev-parse','HEAD')=='0df444a360eaa60ab8c11dca51a86af692955474'
Path('results/native.json').write_text(json.dumps({'lean':version,'archive':loader['ASSET'],'mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','formal':formal,'packages':pkgs},indent=2)+'\n',encoding='utf-8')
with open(os.environ['GITHUB_ENV'],'a',encoding='utf-8',newline='\n') as env:
    env.write('W9061598_LEAN_BIN='+str(lean.parent)+'\n')
print(version,flush=True)
