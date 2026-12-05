"""Independently bind the clean native proof receipt to the canonical Git sources and binary products."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

base=Path('research/bit-prefix/basis')
receipt=base/'clean-pinned-million.json'
data=json.loads(receipt.read_text())
assert data.get('complete') and len(data['modules'])==84
commit=data['source_commit']
packet='research/math-fleet/workers/w47/runs/a154258/'
tree=subprocess.check_output(['git','--git-dir=lean-resume/check/receipt.git','ls-tree','-r',commit,'--',
                              packet+'bit-prefix',packet+'prime-mask']).decode().splitlines()
paths={line.split('\t',1)[1]:line.split()[2] for line in tree}

def blob(source):
    return hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()

def canonical(path, source):
    assert paths[path]==blob(source),path
    return dict(path=path,git_blob=blob(source),sha256=hashlib.sha256(source).hexdigest())

root=Path(data['modules'][0]['command'][-2]).parent
direct=[]
generated=[]
axioms=set()
for rec in data['modules']:
    name=rec['name']
    source=(root/(name+'.lean')).read_bytes()
    assert rec['exit']==0 and rec['verified'] and rec['source_sha256']==hashlib.sha256(source).hexdigest()
    assert not re.search(r'sorryAx|warning:|error:',rec['stdout']+rec['stderr'])
    assert len(rec['products'])==5 and rec['products'].keys()==rec['product_sizes'].keys()
    for product,digest in rec['products'].items():
        binary=(root/product).read_bytes()
        assert len(binary)==rec['product_sizes'][product] and len(binary)>=104
        assert hashlib.sha256(binary).hexdigest()==digest
    for ns in re.findall(r'depends on axioms: \[([^\]]*)\]',rec['stdout']+rec['stderr']):
        axioms.update(n.strip() for n in ns.split(',') if n.strip())
    if re.fullmatch(r'WordPart\d{2}',name) or name=='BitWords1000000':
        generated.append(dict(name=name,git_blob=blob(source),sha256=rec['source_sha256']))
    else:
        candidates=[p for p,h in paths.items() if h==blob(source) and p.endswith('/'+name+'.lean')]
        assert candidates,name
        direct.append(canonical(candidates[0],source))
assert axioms=={'propext','Classical.choice','Quot.sound'}
original=(base.parent/'BitWords1000000.lean').read_bytes()
assert hashlib.sha256(original).hexdigest()==data['word_partition']['original_source_sha256']
direct.append(canonical(packet+'bit-prefix/BitWords1000000.lean',original))
assert len(direct)==68 and len(generated)==17
last=data['modules'][-1]
assert last['name']=='ExactBasisMillion' and 'A154258.Bits.Cert1000000.Basis.exact_million' in last['stdout']
verifier=(base/'rebuild-million.py').read_bytes(); partition=(base/'partition-words.py').read_bytes()
summary=dict(source_commit=commit,range_inclusive=[5,1000000],integers=999996,
             lean=data['lean'],formal_conjectures='9097e2f90e66d2f6244209cb1c07f7120d17ec53',
             mathlib='0df444a360eaa60ab8c11dca51a86af692955474',lean_modules=84,
             validated_binary_products=420,all_exit_zero=True,compiler_warnings=0,
             observed_axioms=sorted(axioms),final_complete_stdout=last['stdout'],
             clean_receipt_git_blob=blob(receipt.read_bytes()),
             clean_receipt_sha256=hashlib.sha256(receipt.read_bytes()).hexdigest(),
             verifier_git_blob=blob(verifier),partition_generator_git_blob=blob(partition),
             source_files_in_canonical_commit=direct,exact_word_partition_inputs=generated)
(base/'clean-pinned-million-source-audit.json').write_text(json.dumps(summary,indent=2)+'\n')
print('Verified 68 canonical sources, 17 partitioned inputs, 84 zero-exit modules and 420 products')
