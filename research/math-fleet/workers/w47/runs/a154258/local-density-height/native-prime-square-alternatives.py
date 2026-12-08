from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess

case = 'prime-square'
cfg = {
  "head": "875988b471c834171da694b8d1dec59085454845",
  "relative": "research/math-fleet/workers/w47/runs/a154258/local-density-height/PrimeSquareAlternatives.lean",
  "checkout": "proofs",
  "blob": "9fae990be3c3e2285b64987e39f3b3aed1aa2a82",
  "module": "PrimeSquareAlternatives",
  "ns": "A154258.PrimeSquareAlternatives.",
  "exports": [
    "fib_period_six",
    "fib_period_multiples",
    "fib_six_seed",
    "fib_growth_pair",
    "square_mod_three",
    "nonsquare_of_two_mod_six",
    "arbitrarily_late_competitor",
    "prime_unit_witness",
    "competitor_reconstruction"
  ]
}
head, relative, module = cfg['head'], cfg['relative'], cfg['module']
repo = Path(cfg['checkout'])
assert subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()==head
raw=(repo/relative).read_bytes()
assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==cfg['blob']
out=Path('result/modules')/case
out.mkdir(parents=True,exist_ok=True)
(out/(module+'.lean')).write_bytes(raw)
fc=Path('formal').resolve()
lake=Path(os.environ['FIBONACCI_NATIVE_LAKE'])
(fc/(module+'.lean')).write_bytes(raw)
names=[cfg['ns']+x for x in cfg['exports']]
def run(label,cmd):
    (out/(label+'.command.json')).write_text(json.dumps({'cwd':str(fc),'argv':list(map(str,cmd))},indent=2),encoding='utf-8')
    with (out/(label+'.stdout')).open('wb') as so,(out/(label+'.stderr')).open('wb') as se:
        proc=subprocess.run(cmd,cwd=fc,stdout=so,stderr=se,timeout=7000)
    (out/(label+'.exit')).write_text(str(proc.returncode)+'\n',encoding='utf-8')
    for ext in ['stdout','stderr']:
        print((out/(label+'.'+ext)).read_text(encoding='utf-8',errors='replace'),flush=True)
    assert proc.returncode==0,label
    return (out/(label+'.stdout')).read_text(encoding='utf-8')
obj=Path('.lake/build/lib/lean')/(module+'.olean')
(fc/obj).parent.mkdir(parents=True,exist_ok=True)
run('original',[lake,'env','lean','-DwarningAsError=true','-o',str(obj),module+'.lean'])
assert (fc/obj).is_file()
auditFile=fc/(module+'AuditExports.lean')
auditFile.write_text('import '+module+'\n'+''.join('#print axioms '+name+'\n' for name in names),encoding='utf-8',newline='\n')
text=run('axioms',[lake,'env','lean','-DwarningAsError=true',auditFile.name])
axioms={}
for name in names:
    lines=[line for line in text.splitlines() if line.startswith("'"+name+"' ")]
    assert len(lines)==1,(name,lines)
    msg=lines[0].split("' ",1)[1]
    if msg=='does not depend on any axioms':
        values=[]
    else:
        m=re.fullmatch(r'depends on axioms: \[([^\]]*)\]',msg)
        assert m,(name,msg)
        values=[x.strip() for x in m.group(1).split(',') if x.strip()]
    assert set(values)<={'propext','Classical.choice','Quot.sound'},(name,values)
    axioms[name]=values
(out/'receipt.json').write_text(json.dumps({'sourceCommit':head,'source':relative,'sha256':sha256(raw).hexdigest(),'objectSha256':sha256((fc/obj).read_bytes()).hexdigest(),'sourceBlob':cfg['blob'],'version':Path('result/lean-version.txt').read_text().strip(),'exports':axioms,'exit':0},indent=2)+'\n',encoding='utf-8')
