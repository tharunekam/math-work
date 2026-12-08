from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess

import sys

case = sys.argv[1]
cfg = {
  "orbit": {
    "head": "a65c94f0c7d46b4f39e34440347ea22c56be493b",
    "relative": "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/FrobeniusOrbitDescent.lean",
    "checkout": "proofs",
    "blob": "9d77341c54f270b30fd4ffc57b97f42a616c864a",
    "ns": "A154258.FrobeniusOrbits.",
    "module": "FrobeniusOrbitDescent",
    "exports": [
      "orbit_root_iff",
      "scalar_orbit_congruence",
      "geometric_marker_order",
      "coprime_marker_product"
    ]
  },
  "residue": {
    "head": "a65c94f0c7d46b4f39e34440347ea22c56be493b",
    "relative": "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/ResidueClassDivisor.lean",
    "checkout": "proofs",
    "blob": "b5648b7253f2be065a8930320e8060b67b0e05e7",
    "ns": "A154258.ResidueDivisors.",
    "module": "ResidueClassDivisor",
    "exports": [
      "factor_pair_congruence",
      "congruence_step",
      "crossing_lower_bounds",
      "odd_trace_interval",
      "trace_discriminant"
    ]
  }
}[case]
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
