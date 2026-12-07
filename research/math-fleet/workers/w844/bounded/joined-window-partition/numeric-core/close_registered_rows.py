"""Bind the original checked rows to either complete or subdivided operand certificates."""
from pathlib import Path
import re,json,sys,hashlib
p=Path(__file__).resolve().parent
segment=int(sys.argv[1])
spec=sys.argv[2:]
assert segment in [0,1] and len(spec)==8
ns='W844MiddleSlice4_1.RowCertificate'
code=(p/'RowCompleteSegments.lean').read_text()
a=code.index(f'theorem tail{segment}_8 :')
first=983040+segment*32768
goal_name=f'segment_{first}'
b=code.index('\n\n',code.index('exact tail'+str(segment)+'_0',a))
body=code[a:b]
deps=[]
for i,mode in enumerate(spec):
 old=f'check{segment}_{i}.down'
 if mode=='direct':deps.append(f'Row_check{segment}_{i}')
 else:
  assert mode in ['Sub','Micro']
  family=f'{mode}{segment}_{i}';deps.append(family+'Full')
  assert body.count(old)==1
  body=body.replace(old,f'{family}.registered_group')
s='module\n'+''.join('public import '+n+'\n' for n in deps)+'\n@[expose] public section\nlocal notation "ℤ" => Int\nnamespace '+ns+'\nopen W844Large4 Prepared Joined SegmentSplit\n'+body+'\nend '+ns+'\n#print axioms '+ns+'.'+goal_name+'\n'
name=f'RegisteredSegment{segment}'
(p/(name+'.lean')).write_text(s)
(p/(name+'-map.json')).write_text(json.dumps({'registration':'Joined.run 32768 2 983040','segment':first,'exact_original':'RowCompleteSegments.lean','operand_sources':deps,'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()},indent=2)+'\n')
