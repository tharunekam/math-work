"""Bisect a measured release leaf on one new sign. Its output may be refined again."""
import argparse
from pathlib import Path
import hashlib
import json
import re

PINS = {(6,7,8),(7,8,9),(6,7,9),(6,8,9),(4,5,6),(7,10,11),(5,7,9)}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def get_verified(folder, path, hashes):
    raw=(folder/path).read_bytes()
    if digest(raw)!=hashes[path]:
        raise ValueError(f'Manifest mismatch for {path}')
    return raw.decode()

def write(root,path,text):
    where=root/path
    where.parent.mkdir(parents=True,exist_ok=True)
    where.write_text(text)
    return digest(text.encode())

def produce(parent_folder, leaf, pin, out, number=1):
    parent=json.loads((parent_folder/'manifest.json').read_text())
    if not re.fullmatch(r'H[1-4]',leaf) or number<1:
        raise ValueError('Invalid leaf or next reduction number')
    selected=next(row for row in parent['leaves'] if row['hypothesis']==leaf)
    inherited=selected['pins']
    if (len(pin)!=3 or not 0<=pin[0]<pin[1]<pin[2]<16 or
        pin in PINS or pin in {tuple(p[:3]) for p in inherited}):
        raise ValueError('Expected a fresh increasing triple on Fin 16')
    prior_name=Path(parent['reduction']).stem
    parent_module='R_'+prior_name.replace('.','_')
    parent_type='OMA.'+parent_module+'.'+leaf
    assert selected['type']==parent_type
    source=get_verified(parent_folder,parent['reduction'],parent['sha256'])
    adapter=get_verified(parent_folder,selected['bridge'],parent['sha256'])
    block=re.search(r'(?ms)^def '+leaf+r' : Prop :=\n(.*?)\n\n(?=def H\d+ : Prop|theorem main :)',source)
    if not block:
        raise ValueError('The selected parent hypothesis is absent')
    conclusion='  joined 4 4 ∨ joined 5 3'
    if not block[1].endswith(conclusion):
        raise ValueError('Unexpected parent conclusion')
    prefix=block[1][:-len(conclusion)]
    target=prior_name+'.'+leaf+'.R'+str(number)
    ns='OMA.R_'+target.replace('.','_')
    g='g '+' '.join(map(str,pin))
    n=len(inherited)
    ps=['p'+str(i) for i in range(n)]
    extra='p'+str(n)
    lines=['import OMAReductions.'+parent_module,'','/-! Split the remaining orientation at '+prior_name+'.'+leaf+'. -/',
           '','namespace '+ns,'']
    for i,bit in enumerate(('false','true'),1):
        lines += [f'def H{i} : Prop :=',prefix+'  ('+g+' = '+bit+') →\n'+conclusion,'']
    oldante=' '.join(['hp','noT5','hasF5','noF6','base','branch',*ps])
    lines += ['theorem main : H1 → H2 → '+parent_type+' := by','  intro h1 h2 g','  dsimp only',
              '  intro '+oldante,'  cases '+extra+' : '+g,
              '  · exact h1 g '+oldante+' '+extra,'  · exact h2 g '+oldante+' '+extra,
              '','end '+ns,'']
    files={}; result_path='reductions/'+target+'.lean';files[result_path]=write(out,result_path,'\n'.join(lines))
    kids=[]
    for i,bit in enumerate(('false','true'),1):
        newtype=ns+f'.H{i}'
        marker=' → Outcome g)'
        ipart='hbase hbranch' + ''.join(' '+p for p in ps)
        solverargs='h7_10_11 h579' + ''.join(' '+p for p in ps)
        changes=[(marker,' → '+g+' = '+bit+marker),
                 (parent_type+' := by',newtype+' := by'),
                 (ipart+'\n',ipart+' '+extra+'\n'),
                 (solverargs+' with h | h | h | h',solverargs+' '+extra+' with h | h | h | h')]
        fragment=adapter
        for old,new in changes:
            if fragment.count(old)!=1:raise ValueError('Expected unique parent bridge element: '+old)
            fragment=fragment.replace(old,new)
        f=f'bridges/H{i}.lean';files[f]=write(out,f,fragment)
        kids.append(dict(hypothesis=f'H{i}',pins=inherited+[[*pin,bit=='true']],type=newtype,
                         module_import='OMAReductions.R_'+target.replace('.','_'),
                         proof_path=f'proofs/{target}.H{i}.lean',bridge=f))
    manifest={'upstream_base':parent['upstream_base'],'canonical_parent':prior_name,
              'parent_target':parent_type,'parent_reduction_sha256':parent['sha256'][parent['reduction']],
              'parent_bridge_sha256':parent['sha256'][selected['bridge']],
              'reduction':result_path,'leaves':kids,'sha256':files}
    write(out,'manifest.json',json.dumps(manifest,indent=2)+'\n')
    return manifest

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--parent-dir',required=True,type=Path)
    p.add_argument('--leaf',required=True)
    p.add_argument('--pin',required=True,type=lambda x:tuple(map(int,x.split(','))))
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--number',type=int,default=1)
    a=p.parse_args();result=produce(a.parent_dir,a.leaf,a.pin,a.out,a.number)
    print(result['reduction'],len(result['leaves']))
