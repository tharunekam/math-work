from pathlib import Path
import hashlib, json, subprocess
def git(repo,*args):
    return subprocess.check_output(['git','-C',repo,*args],text=True).strip()
base='c7d5d217d848696320e0b95815a2505311b98cee'
fork='e687df7fc3a62e8414cc46299dd457b6656ac9b1'
formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert git('canonical','rev-parse','HEAD') == fork
assert git('canonical','rev-parse','HEAD^') == base
assert git('formal','rev-parse','HEAD') == formal
assert json.loads(Path('canonical/data/catalog.json').read_bytes())['meta']['upstreamCommit'] == formal
assert Path('formal/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1'
ancestors=[["OMAReductions.R_Erdos1052_erdos_1052_R1","reductions/Erdos1052.erdos_1052.R1.lean","d32512613466869404a92c13482c3df7e30637e52f843218c38d5f8631c901d0"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1","reductions/Erdos1052.erdos_1052.R1.H2.R1.lean","7c7d824d3e16d1aabfba8378f1c9ad49c91321e5cdfcf2f92221226ff99aac9a"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean","6976abc847d992b868eb04c6ec08f8b6918b1959843fa3ba1c9fd1a548ed23ef"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean","bf25d5c712ed8dee7115eb570e46a89879e9d7288b8ba4aeea1e76425bb392e6"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","39fa14c262ea48d2ab7e52b28eed252c77dbfb40037d4b140a1631b91eddd847"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean","080072bb553096324ffb086160728b4ce687525f605d333e2f083eb34302902a"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.lean","ba4573dc66ceaa0fd044859d05ff26000f43325bd7ee26c598f2d41079be8dc0"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.lean","cc3b32eba812a3a15fbf05b8bf147357e66cae7c642d9aefd19a25096a5cf292"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.lean","256e6bed9405847f334e87fae7dc03172e834c9eb0fb3e1b39cdd938259b23ed"],["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2.R1.lean","ec2751335c7bbbc643a01370d2d9bda0b367c76dc5fa1b3210b60457a1b819c9"]]
for module,path,digest in ancestors:
    data=(Path('canonical')/path).read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest, path
assert git('canonical','rev-parse','HEAD:'+ancestors[-1][1]) == '4a63048e368422a9af0701e96280c39e579e769d'
name='reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2.R1.H1.R1.lean'
data=(Path('canonical')/name).read_bytes()
assert hashlib.sha256(data).hexdigest() == '1a6847627ab8fc1cfe8f4110a0f78af2a23135b4385f57dccbf6315bb8ca0067'
blob=git('canonical','rev-parse','HEAD:'+name)
assert blob == '00a477769bb18c03fc8ee9c33c52950261c1b505'
assert git('canonical','diff','--name-status',base,fork)=='A\t'+name
assert git('canonical','rev-parse','HEAD:tools/check.sh')=='811104a5e4640936c6756b6af84cebb84c13f9bc'
meta={'upstream_base':base,'submission_fork':fork,'formal':formal,'tree':git('canonical','rev-parse','HEAD^{tree}'),'path':name,'blob':blob,'ancestors':ancestors}
Path('results').mkdir(exist_ok=True)
Path('results/manifest.json').write_text(json.dumps(meta,indent=2)+'\n')
Path('results/paths.txt').write_text(name+'\n',encoding='utf-8',newline='\n')
import os
import runpy
import sys
import time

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
