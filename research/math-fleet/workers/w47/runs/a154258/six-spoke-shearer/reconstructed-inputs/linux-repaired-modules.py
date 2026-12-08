from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess

import sys

case = sys.argv[1]
cfg = {
  "sampled": {
    "checkout": "sampled",
    "head": "451ea5c89fdb66b7425c3bc98c21657a709cd6ba",
    "relative": "research/math-fleet/workers/w47/runs/a154258/local-density-height/SampledWitnessMatching.lean",
    "module": "SampledWitnessMatching",
    "ns": "A154258.SampledWitnesses.",
    "exports": [
      "occupied_rows",
      "sampled_matching",
      "matching_of_budget",
      "cross_sum_bound"
    ],
    "blob": "45a33676d86fd37acdb81cc4babb8a3e8fc43c4e"
  },
  "sibling": {
    "checkout": "sibling",
    "head": "b3e52669d838982cbf1c853580deb6544112303b",
    "relative": "research/math-fleet/workers/w9061598/runs/13313-39937/successor-prime/sibling-source/SiblingSource.lean",
    "module": "SiblingSource",
    "ns": "E1052.SiblingSource.",
    "exports": [
      "sibling_identity",
      "positive_representative_ge",
      "sibling_column",
      "fixed_C_column_772"
    ],
    "blob": "7bd657b4a3059f582d080687f9f584f629c43059"
  },
  "spokes": {
    "head": "451ea5c89fdb66b7425c3bc98c21657a709cd6ba",
    "relative": "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/SpokeCoverCertificate.lean",
    "checkout": "spokes",
    "blob": "1cb08bbb6fe26c5caae821c4fcc3f1562a81de48",
    "ns": "A154258.SpokeCertificate.",
    "module": "SpokeCoverCertificate",
    "exports": [
      "deletion_ratio_mono",
      "avoidance_ge_polynomial",
      "lost_subset",
      "deletion_card",
      "finite_avoidance_bound",
      "covered_card_le",
      "six_keys",
      "matching_keys",
      "six_rows_valid",
      "matching_rows_valid",
      "six_survivors",
      "matching_survivors"
    ]
  },
  "symbolic": {
    "head": "b3e52669d838982cbf1c853580deb6544112303b",
    "relative": "research/math-fleet/workers/w9061598/runs/13313-39937/successor-prime/rank-six-34-directed/symbolic/SymbolicResidual.lean",
    "checkout": "symbolic",
    "blob": "14625832da8e2692ffdfacf13eb29a8221171bb9",
    "ns": "E1052.SymbolicResidual.",
    "module": "SymbolicResidual",
    "exports": [
      "dvd_multiplier_residual",
      "successor_dvd_containing_exponent",
      "quadratic_character_transfer",
      "unique_bounded_word"
    ]
  },
  "composite": {
    "head": "4504df4a6ac7d14a51cfdcd235d03fb0fabb10bd",
    "relative": "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/CompositeFiberTransfer.lean",
    "checkout": "composite",
    "ns": "A154258.CompositeFibers.",
    "module": "CompositeFiberTransfer",
    "exports": [
      "map_injective_of_unit_discriminant",
      "signed_differences_reflect",
      "sum_equality_iff",
      "equal_fiber_counts"
    ],
    "blob": "c2a7b2d5e64cd7e038a45016cd0f1945de5e1dc5"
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
if case == 'spokes':
    base=(repo/relative).parent
    six=json.loads((base/'all-free-six-cover.json').read_bytes())['census']['rows']
    extended=json.loads((base/'all-seven-eight-cover.json').read_bytes())
    vertices=[7,11,13,17,19,23,29,31]
    def mask(row):
        return sum(1<<vertices.index(q) for q in row['U'])
    def literals(name):
        section=raw.decode().split('def '+name+' : List ',1)[1].split(':= [',1)[1].split(']',1)[0]
        return [[int(n.strip()) for n in row.split(',')] for row in re.findall('⟨([^⟩]+)⟩',section)]
    wanted=[[mask(z),z['j'],z['parity'],int(z['grid']),int(z['invalid_upper']),int(z['survivors'])] for z in six]
    assert len(wanted)==168 and literals('sixRows')==wanted
    wanted=[[mask(z),z['p'],*map(int,z['terms']),int(z['matching_bound'])] for z in extended]
    assert len(wanted)==18 and literals('matchingRows')==wanted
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
