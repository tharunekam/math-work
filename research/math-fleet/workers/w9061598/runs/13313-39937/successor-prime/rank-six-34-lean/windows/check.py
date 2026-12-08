from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess

head='3b1d456d908cebca219f932e87ee83a1b95651b8'
relative='research/math-fleet/workers/w9061598/runs/13313-39937/successor-prime/rank-six-34-lean/DirectedAbundance.lean'
assert subprocess.check_output(['git','-C','source','rev-parse','HEAD'],text=True).strip()==head
raw=(Path('source')/relative).read_bytes()
assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='56a97cf51010128332b03a4ff3f99c0d67350b1c'
out=Path('results/catalogue')
out.mkdir(exist_ok=True)
(out/'DirectedAbundance.lean').write_bytes(raw)
fc=Path('formal').resolve()
lake=Path(os.environ['W9061598_LEAN_BIN'])/'lake.exe'
module='E1052AuditCatalogue'
(fc/(module+'.lean')).write_bytes(raw)
exports=['retained_bounds','shortfall_le_reciprocals','exists_lt_of_scaled_gap','catalogue_indices','all_blocks_checked','catalogue_bounds','catalogue_forces_small']
names=['E1052.DirectedAbundance.'+x for x in exports]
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
auditFile=fc/'E1052AuditExports.lean'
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
(out/'receipt.json').write_text(json.dumps({'sourceCommit':head,'source':relative,'sha256':sha256(raw).hexdigest(),'objectSha256':sha256((fc/obj).read_bytes()).hexdigest(),'rows':5720,'exports':axioms,'exit':0},indent=2)+'\n',encoding='utf-8')
