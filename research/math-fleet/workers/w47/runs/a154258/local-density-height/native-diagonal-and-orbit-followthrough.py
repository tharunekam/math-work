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
    "head": "67a6986d186d4334ab43df1703b232909ef6ea28",
    "relative": "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/FrobeniusOrbitDescent.lean",
    "checkout": "proofs",
    "blob": "cf2b093de549ba3648daf29971a7550ba0b97606",
    "module": "FrobeniusOrbitDescent",
    "ns": "A154258.FrobeniusOrbits.",
    "exports": [
      "orbit_root_iff",
      "scalar_orbit_congruence",
      "geometric_marker_order",
      "coprime_marker_product"
    ]
  },
  "diagonal": {
    "head": "67a6986d186d4334ab43df1703b232909ef6ea28",
    "relative": "research/math-fleet/workers/w47/runs/a154258/local-density-height/DiagonalFibonacciConic.lean",
    "checkout": "proofs",
    "blob": "51afca5e633e056cd655ecb29067b2c1db7a22ae",
    "module": "DiagonalFibonacciConic",
    "ns": "A154258.Diagonal.",
    "exports": [
      "fib_add_two",
      "fib_add_succ",
      "fib_add_plain",
      "cassini",
      "fib_double",
      "fib_double_succ",
      "diagonal_conic",
      "normConstant_nonzero",
      "linear_difference",
      "square_difference",
      "signed_shift_difference",
      "even_shift_difference"
    ]
  },
  "gap": {
    "head": "67a6986d186d4334ab43df1703b232909ef6ea28",
    "relative": "research/math-fleet/workers/w47/runs/a154258/local-density-height/PellConicGap.lean",
    "checkout": "proofs",
    "blob": "e869670f178d45e4b800832aa050b9f99ce0073f",
    "module": "PellConicGap",
    "ns": "A154258.ConicGap.",
    "exports": [
      "split_gap",
      "nonsplit_gap",
      "pell_gap",
      "affine_gap"
    ]
  },
  "bridge": {
    "head": "67a6986d186d4334ab43df1703b232909ef6ea28",
    "relative": "research/math-fleet/workers/w47/runs/a154258/local-density-height/DiagonalModularGap.lean",
    "checkout": "proofs",
    "blob": "508c667fe475abcdacd689e7253c7c9b1bc193ca",
    "module": "DiagonalModularGap",
    "ns": "A154258.Diagonal.",
    "exports": [
      "omitted_diagonal_residue"
    ]
  },
  "rank": {
    "head": "67a6986d186d4334ab43df1703b232909ef6ea28",
    "relative": "research/math-fleet/workers/w47/runs/a154258/local-density-height/FibonacciRecurrenceRanks.lean",
    "checkout": "proofs",
    "blob": "38d8fbbeb3f3ad138a6b63f54a77dbfe335c5475",
    "module": "FibonacciRecurrenceRanks",
    "ns": "A154258.RecurrenceRanks.",
    "exports": [
      "advance_pair",
      "two_zeros_force_fibonacci_zero",
      "zeros_at_fibonacci_displacements"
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
