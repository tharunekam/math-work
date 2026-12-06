"""Compare two native Lean proofs on exactly the same public theorem and original weighted data."""
from hashlib import sha1, sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import json
import os
import re
import runpy
import shutil
import subprocess

here = Path(__file__).resolve().parent
evidence = here.parents[1]
loader = evidence / 'late-primes/admissible-components/review/windows/check.py'
raw = loader.read_bytes()
assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest() == '8c0b8fb00eb8392100d37c716d3695d96b1bbb6f'
api = runpy.run_path(str(loader))
report = api['RESULT']
build = api['BUILD']
(report/'sources').mkdir(parents=True)
build.mkdir(parents=True)
head = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert head == os.environ['GITHUB_SHA']
base = 'repos/tharunekam/math-work/actions/artifacts/16009314409'
meta = json.loads(subprocess.check_output(['gh','api',base]))
assert meta['workflow_run']['id'] == 47650744205 and meta['digest'] == 'sha256:11160256b3a2ec7e97d17711864e4cff651c74650a5372dc676667bf21dfa2f2'
original = subprocess.check_output(['gh','api',base+'/zip'])
assert sha256(original).hexdigest() == meta['digest'][7:]
sources = {'WeightedCover':'3eb15fbcd5ef4287b78cef23f49d4e64c38ab52eeffd840c10def20e5f58ec24',
           'Spec139':'d2bd56ec57c5249868b5d3113cf8baa19fb47b395a48fe007b1ef4e56198d4fb'}
with ZipFile(BytesIO(original)) as z:
    for name,digest in sources.items():
        raw = z.read('sources/'+name+'.lean')
        assert sha256(raw).hexdigest()==digest
        (build/(name+'.lean')).write_bytes(raw)
    witness = z.read('sources/Kernel139P135L0000.lean')
assert sha256(witness).hexdigest() == 'a11edcbff9b78e27604f24d38e7991ab4841a9a3b5d5b4ca07416fb969ce5140'
for mod in ('PackedRows','PackedCover','PackedCyclic','CyclicCover'):
    shutil.copyfile(here.parent/'packed-residue'/(mod+'.lean'),build/(mod+'.lean'))
for mod in ('GuardedDigits','GuardedCover','Control139','Guarded139'):
    shutil.copyfile(here/(mod+'.lean'),build/(mod+'.lean'))
def declarations(text):
    return re.findall(r'^#print axioms (\w+(?:\.\w+)*)$',text,re.M)
names = 'WeightedCover PackedRows GuardedDigits PackedCover PackedCyclic CyclicCover GuardedCover Spec139 Control139 Guarded139'.split()
witness_name = 'blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r6'
baseline = witness.decode('utf-8').splitlines()
for name in ('Control139','Guarded139'):
    test = (build/(name+'.lean')).read_text(encoding='utf-8').splitlines()
    assert len([line for line in test if line.startswith('private def '+witness_name)])==3
    for line in test:
        if line.startswith('private def '+witness_name) or line.startswith('theorem '+witness_name+' :'):
            assert line in baseline
    assert declarations('\n'.join(test))==['Fleet687.Exact139.'+witness_name]
lean = api['toolchain']()
version = subprocess.check_output([lean,'--version'],text=True).strip()
assert '4.33.1' in version and api['KERNEL'] in version
record = {'worker_commit':head,'version':version,'official_asset':api['ASSET'],'modules':{},'complete':False}
api['save'](report/'kernel.json',record)
for name in names:
    body = (build/(name+'.lean')).read_text(encoding='utf-8')
    namespace = re.search(r'^namespace (\w+(?:\.\w+)*)$',body,re.M)
    decls=[d if '.' in d else namespace[1]+'.'+d for d in declarations(body)]
    api['compile_module'](lean,name,decls,record)
    shutil.copyfile(build/(name+'.olean'),report/(name+'.olean'))
record['complete'] = True
api['save'](report/'kernel.json',record)
