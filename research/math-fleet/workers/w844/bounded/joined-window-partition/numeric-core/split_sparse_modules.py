"""Isolate the exact sparse source's individual equalities for a serial local check."""
from pathlib import Path
import re,json,hashlib
p=Path(__file__).resolve().parent
meta=json.loads((p/'sparse-boundaries.json').read_text())
s=next((p/'sparse-segmented/proofs').glob('*.lean')).read_text()
assert meta['source']['sha256']==hashlib.sha256(s.encode()).hexdigest()
ns='W844MiddleSlice4_1.RowCertificate'
preamble='\n@[expose] public section\nlocal notation "ℕ" => Nat\nlocal notation "ℤ" => Int\n\nnamespace '+ns+'\nopen W844Large4 Prepared Joined SegmentSplit\n'
a=s.index('private def removedBits');b=s.index('private def g0',a)
helper=s[a:b].replace('private def','def')
(p/'SparseMaskValues.lean').write_text('module\npublic import RowSharedValues\n'+preamble+helper+'\nend '+ns+'\n')
for slug in meta['groups']:
 name='Micro'+slug
 a=s.index('namespace '+name+'\n')
 b=s.index('end '+name+'\n',a)
 section=s[a:b].split('namespace '+name+'\n')[1]
 blocks=section.strip().split('\n\n')
 val=[];tests=[];tail=[]
 for block in blocks:
  if block.startswith('private def '):val.append(block.replace('private ','',1))
  elif 'noncomputable def unit' in block:tests.append(block.replace('private ','',1))
  else:tail.append(block.replace('private ','',1))
 assert len(tests)==8 and len(tail)==9,(len(tests),len(tail))
 def file(n,deps,blocks,prints):
  (p/(name+n+'.lean')).write_text('module\n'+''.join('public import '+v+'\n' for v in deps)+preamble+'namespace '+name+'\n'+'\n\n'.join(blocks)+'\nend '+name+'\nend '+ns+'\n'+''.join('#print axioms '+ns+'.'+name+'.'+v+'\n' for v in prints))
 file('Values',['SparseMaskValues'],val,[])
 for i,test in enumerate(tests):
  file('Unit'+str(i),[name+'Values'],[test],['unit'+str(i)])
 file('Full',[name+'Unit'+str(i) for i in range(8)]+['BlockConcatenate'],tail,['registered_group'])
