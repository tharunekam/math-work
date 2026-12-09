"""Compare the strengthened target and all source-level projections with one canonical tree."""
import argparse
import hashlib
import json
from pathlib import Path
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('upstream',type=Path)
parser.add_argument('contract',type=Path)
parser.add_argument('--commit',required=True)
parser.add_argument('--pointwise',action='store_true')
args=parser.parse_args()
root=args.upstream.resolve()
base=Path(__file__).resolve().parent
sources={'R1':'Erdos1052.erdos_1052.R1.H2.R1.H1.R1','R2':'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1','target':'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1'}
files={k:root/'reductions'/(v+'.lean') for k,v in sources.items()}
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
spaces=lambda text:' '.join(text.split())
prefix='Pointwise' if args.pointwise else 'Strong'
fromFive=(base/(prefix+'Five.lean')).read_text()
strong=(base/(prefix+'Canonical.lean')).read_text()
contract=args.contract.read_text()
field_names=['facts','kernel_balance_one','prime_dvd_prime_pow','five_dvd_two_pow_add_one','simple_of_unique_repeated']
projections={}
for name in field_names:
    key='R2' if name=='simple_of_unique_repeated' else 'R1'
    source=files[key].read_text()
    declaration=source.split('theorem '+name,1)[1].split(' :=',1)[0]
    depth=0
    for i,c in enumerate(declaration):
        if c in '({[':depth+=1
        elif c in ')}]':depth-=1
        elif c==':' and depth==0:break
    field=f'{name} : ∀ {declaration[:i].strip()}, {declaration[i+1:].strip()}'
    assert spaces(field) in spaces(contract),name
    namespace=re.search(r'(?m)^namespace (OMA\.\S+)',source)[1]
    projections[name]=namespace+'.'+name
    assert strong.count(projections[name])==1,name
actual_h1=files['target'].read_text().split('def H1 : Prop := ',1)[1].split('\n\n',1)[0]
old='64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →'
assert actual_h1.count(old)==1
replacement='' if args.pointwise else '4 ≤ n.factorization 41 →'
expected=actual_h1.replace(old,replacement)
for source in (fromFive,strong):
    found=source.split('def Statement : Prop := ',1)[1].split('\n\n',1)[0]
    assert spaces(found)==spaces(expected)
checked_body=fromFive.split('theorem fromFive (input : Portable8191Inputs) : Statement := by\n',1)[1].split('\n\nend ',1)[0]
for name in field_names:
    assert checked_body.count('input.'+name)==1
    checked_body=checked_body.replace('input.'+name,projections[name])
direct_body=strong.split('theorem forced : Statement := by\n',1)[1].split('\n\nend ',1)[0]
assert checked_body==direct_body
assert 'input.' not in direct_body and 'Portable8191Inputs' not in strong
result={'canonical_commit':args.commit,'canonical_files':{k:{'path':str(v.relative_to(root)),'git_blob':blob(v.read_bytes()),'sha256':sha(v.read_bytes())} for k,v in files.items()}, 'contract_sha256':sha(args.contract.read_bytes()),'checked_source_sha256':sha(fromFive.encode()),'canonical_source_sha256':sha(strong.encode()),'substitutions':projections,'target_delta':{'removed':old,'inserted':replacement},'body_agreement':'byte-identical after five call-site substitutions','status':'passed'}
(base/('pointwise-source-verification.json' if args.pointwise else 'source-verification.json')).write_text(json.dumps(result,indent=2)+'\n')
