"""Emit a clean W138 reduction and independent seven-plus-split-pin solver adapters."""
import argparse
import hashlib
from itertools import product
import json
from pathlib import Path
import re

PARENT = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2'
PARENT_BLOB = '3462c696acc98632d11eea31cf014a0d1b1068fb'
BRIDGE_BLOB = '172bf14dd012ef4e19ee5d4232d1a97720563578'
LEAF = PARENT + '.H1'
FIXED = {(6,7,8), (7,8,9), (6,7,9), (6,8,9), (4,5,6), (7,10,11), (5,7,9)}

def verified(path, blob):
    data = path.read_bytes()
    actual = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    if actual != blob:
        raise ValueError(f'{path}: expected Git blob {blob}, got {actual}')
    return data.decode()

def module(problem):
    return 'R_' + problem.replace('.', '_')

def expression(pin):
    return 'g ' + ' '.join(map(str,pin))

def save(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return hashlib.sha256(text.encode()).hexdigest()

def generate(parent_file, bridge_file, output, pins, number=1):
    if len(pins) not in (1,2) or len(set(pins))!=len(pins) or any(p in FIXED for p in pins):
        raise ValueError('Choose one or two distinct new orientation triples')
    if not (isinstance(number,int) and number>=1):
        raise ValueError('Reduction number must be positive')
    for pin in pins:
        if len(pin)!=3 or not (0<=pin[0]<pin[1]<pin[2]<16):
            raise ValueError(f'Invalid increasing triple on Fin 16: {pin}')
    parent = verified(parent_file, PARENT_BLOB)
    bridge = verified(bridge_file, BRIDGE_BLOB)
    target = LEAF + '.R' + str(number)
    ns = 'OMA.' + module(target)
    body = parent.split('def H1 : Prop :=\n',1)[1].split('\n/-- Subcase',1)[0].strip('\n')
    conclusion='  joined 4 4 ∨ joined 5 3'
    if not body.endswith(conclusion):
        raise ValueError('Unexpected canonical statement structure')
    prefix=body[:-len(conclusion)]
    bit_cases=list(product(('false','true'),repeat=len(pins)))
    files = {}
    reduction = ['import OMAReductions.'+module(PARENT), '',
                 '/-! Split the remaining Erdős 107 orientation cases for '+LEAF+'. -/', '', 'namespace '+ns, '']
    for i,bits in enumerate(bit_cases,1):
        eqs=['('+expression(pin)+' = '+bit+') →' for pin,bit in zip(pins,bits)]
        reduction += [f'def H{i} : Prop :=',prefix+'  '+' '.join(eqs)+'\n'+conclusion,'']
    hyps=[f'h{i}' for i in range(1,len(bit_cases)+1)]
    reduction += ['theorem main : '+' → '.join(n.upper() for n in hyps)+' →',
                  '    OMA.'+module(PARENT)+'.H1 := by','  intro '+' '.join(hyps)+' g',
                  '  dsimp only','  intro hp noT5 hasF5 noF6 base branch',
                  '  '+' <;> '.join(f'cases p{j} : {expression(pin)}' for j,pin in enumerate(pins))]
    args=' '.join('p'+str(j) for j in range(len(pins)))
    for h in hyps:
        reduction.append('  · exact '+h+' g hp noT5 hasF5 noF6 base branch '+args)
    reduction += ['','end '+ns,'']
    target_path='reductions/'+target+'.lean'
    files[target_path]=save(output/target_path,'\n'.join(reduction))
    leafrows = []
    for index,bits in enumerate(bit_cases,1):
        old_sh='g 7 10 11 = false → g 5 7 9 = false → Outcome g)'
        added=' '.join(expression(pin)+' = '+bit+' →' for pin,bit in zip(pins,bits))
        new_sh='g 7 10 11 = false → g 5 7 9 = false →\n      '+added+' Outcome g)'
        edits=[
            ('namespace W138Bridge','namespace W138LeafBridge'),
            ('end W138Bridge','end W138LeafBridge'),
            ('theorem semanticToH1','theorem semanticToLeaf'),
            (old_sh,new_sh),
            ('OMA.'+module(PARENT)+'.H1 := by',ns+f'.H{index} := by'),
            ('intro hp no5 _ no6 hbase hbranch','intro hp no5 _ no6 hbase hbranch '+args),
            ('h456 h7_10_11 h579 with h | h | h | h','h456 h7_10_11 h579 '+args+' with h | h | h | h'),
        ]
        fragment=bridge
        for old,new in edits:
            if fragment.count(old)!=1:raise ValueError('Unexpected bridge text: '+old)
            fragment=fragment.replace(old,new)
        path=f'bridges/H{index}.lean';files[path]=save(output/path,fragment)
        leafrows.append({'hypothesis':f'H{index}','pins':[[*p,val=='true'] for p,val in zip(pins,bits)],
                         'type':ns+f'.H{index}','module_import':'OMAReductions.'+module(target),
                         'proof_path':f'proofs/{target}.H{index}.lean','bridge':path})
    manifest={'upstream_base':'10f4dc99410f69749c44cd8df1e0dfe4e1c004a5','canonical_parent':PARENT,
              'canonical_parent_blob':PARENT_BLOB,'adapter_blob':BRIDGE_BLOB,'reduction':target_path,
              'leaves':leafrows,'sha256':files}
    save(output/'manifest.json',json.dumps(manifest,indent=2)+'\n')
    return manifest

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--parent',required=True,type=Path)
    p.add_argument('--bridge',required=True,type=Path)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--number',type=int,default=1)
    p.add_argument('--pin',action='append',required=True,type=lambda t:tuple(map(int,t.split(','))))
    a=p.parse_args()
    manifest=generate(a.parent,a.bridge,a.out,a.pin,a.number)
    print(manifest['reduction'],len(manifest['leaves']))
