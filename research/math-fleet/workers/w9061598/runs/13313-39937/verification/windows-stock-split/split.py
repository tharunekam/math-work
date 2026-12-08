from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess

location='research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/SplitEventPrimes.lean'
source=Path('science')/location
content=source.read_bytes()
base='f7644df163d39aae65852a1f08e97097b401fb25'
head=subprocess.check_output(['git','-C','science','rev-parse','HEAD'],text=True).strip()
assert head==base
assert sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()=='c757959a11122794615e02e6c9487c6425f1a5ea'
out=Path('results/split')
out.mkdir(exist_ok=True)
(out/'SplitEventPrimes.lean').write_bytes(content)
fc=Path('formal').resolve()
lake=Path(os.environ['W9061598_LEAN_BIN'])/'lake.exe'
names=['A154258.SplitEvents.'+n for n in ['power_ne_neg_one_of_odd_annihilator','binet_norm_ne_neg_one','binet_frobenius_fixed','binet_order_dvd_pred']]
def check(label,name,data):
    file=fc/name
    file.write_bytes(data)
    cmd=[str(lake),'env','lean','-DwarningAsError=true',name]
    (out/(label+'.command.json')).write_text(json.dumps({'cwd':str(fc),'argv':cmd},indent=2),encoding='utf-8')
    proc=subprocess.run(cmd,cwd=fc,capture_output=True,timeout=3000)
    (out/(label+'.stdout')).write_bytes(proc.stdout)
    (out/(label+'.stderr')).write_bytes(proc.stderr)
    (out/(label+'.exit')).write_text(str(proc.returncode)+'\n',encoding='utf-8')
    print(proc.stdout.decode('utf-8','replace'),proc.stderr.decode('utf-8','replace'),flush=True)
    assert proc.returncode==0
    return proc.stdout.decode('utf-8')
check('original','W47SplitExact.lean',content)
audit=check('axioms','W47SplitAxioms.lean',content+b'\n'+''.join('#print axioms '+n+'\n' for n in names).encode())
allowed={'propext','Classical.choice','Quot.sound'}
result={}
for name in names:
    matching=[line for line in audit.splitlines() if line.startswith("'"+name+"' ")]
    assert len(matching)==1,(name,matching)
    tail=matching[0].split("' ",1)[1]
    if tail=='does not depend on any axioms':
        ax=[]
    else:
        m=re.fullmatch(r'depends on axioms: \[([^\]]*)\]',tail)
        assert m,(name,tail)
        ax=[x.strip() for x in m.group(1).split(',') if x.strip()]
    assert set(ax)<=allowed,(name,ax)
    result[name]=ax
(out/'receipt.json').write_text(json.dumps({'commit':head,'source':location,'sha256':sha256(content).hexdigest(),'axioms':result,'exit':0},indent=2)+'\n',encoding='utf-8')
