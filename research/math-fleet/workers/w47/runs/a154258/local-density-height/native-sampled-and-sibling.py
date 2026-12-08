from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess

import sys

cfg = {
  "sampled": {
    "checkout": "source",
    "head": "1751d494d441625fa3f6a5d42b53e06d06ceaee3",
    "relative": "research/math-fleet/workers/w47/runs/a154258/local-density-height/SampledWitnessMatching.lean",
    "module": "SampledWitnessMatching",
    "ns": "A154258.SampledWitnesses.",
    "exports": [
      "occupied_rows",
      "sampled_matching",
      "matching_of_budget",
      "cross_sum_bound"
    ],
    "blob": "264cd1c9cb9962936c0cd5426b2396fcdc5aeaf9"
  },
  "sibling": {
    "checkout": "sibling",
    "head": "a162c8e3ea9e29b03da89f09031f5972914cac62",
    "relative": "research/math-fleet/workers/w9061598/runs/13313-39937/successor-prime/sibling-source/SiblingSource.lean",
    "module": "SiblingSource",
    "ns": "E1052.SiblingSource.",
    "exports": [
      "sibling_identity",
      "positive_representative_ge",
      "sibling_column",
      "fixed_C_column_772"
    ],
    "blob": "2473a56f344e42c1603aa9b6edc26bd923c78e0e"
  }
}[sys.argv[1]]
head, relative, module = cfg['head'], cfg['relative'], cfg['module']
repo = Path(cfg['checkout'])
assert subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()==head
raw=(repo/relative).read_bytes()
assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==cfg['blob']
out=Path('results')/module
out.mkdir(parents=True,exist_ok=True)
(out/(module+'.lean')).write_bytes(raw)
fc=Path('formal').resolve()
lake=Path(os.environ['W9061598_LEAN_BIN'])/'lake.exe'
(fc/(module+'.lean')).write_bytes(raw)
names=[cfg['ns']+v for v in cfg['exports']]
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
(out/'receipt.json').write_text(json.dumps({'sourceCommit':head,'source':relative,'sha256':sha256(raw).hexdigest(),'objectSha256':sha256((fc/obj).read_bytes()).hexdigest(),'sourceBlob':cfg['blob'],'leanVersion':Path('results/lean-version.txt').read_text().strip(),'exports':axioms,'exit':0},indent=2)+'\n',encoding='utf-8')
