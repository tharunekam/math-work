"""Review the actual four Lean sources, independent of their generator."""
import ast,hashlib,json,re
from math import gcd
from pathlib import Path
from array import array

root = Path(__file__).resolve().parent / 'verified-sources'
src=[root / ('TwentyCensus' + part + '.lean') for part in ('Field', 'Projection', 'Families', 'Exact')]
names={}
for p in src:
 for sec in p.read_text().split('\nsection\n')[1:]:
  sec=sec.split('\nend\n')[0]
  m=re.search(r'^def ([a-zA-Z][\w]+).*?\s:=\s*(.*)\Z',sec,re.S|re.M)
  if m:names[m[1]]=m[2].strip()
  else:
   n=re.search(r"^def (\w+)",sec,re.M)
   if n:names[n[1]]=sec[n.end():]

def literal(name):return ast.literal_eval(names[name])

def packed(name):return int(re.search(r'0x[0-9a-f]+',names[name])[0],16)

M=1048575
powers=array('I')
w=1
for i in range(M):
 powers.append(w)
 w=w<<1
 if w&(1<<20):w^=(1<<20)|9
assert w==1 and len(set(powers))==M
def value(d,j):
 return 0 if j==M else powers[(d*j)%M]
def check(d,b,rows):
 inputs=[]
 for start,l,r in rows:
  assert value(1,l)==start and value(1,r)==(start^1)
  assert value(d,l)^value(d,r)==b
  inputs.extend([start,start^1])
 assert len(inputs)==len(set(inputs))==6
ref=packed('twentyRefExponent')
classes=[(ref>>(20*i))&M for i in range(1299)]
logs=[]
for i in range(12):
 group=literal(f'twentyFullLogBlock{i:02}')
 for d,b,ps in group:
  check(d,b,ps)
  logs.append(d)
assert len(logs)==1288 and logs==classes[:1288]
shifts=[int(a) for a in re.findall(r'=>\s*(\d+)',names['twentyAgreementShift'])]
assert len(shifts)==10
for d,k in zip(classes[1288:1298],shifts):
 g=gcd(abs(d-(1<<k)),M)
 assert g*(g+1)>M*4
for d,b in ((25559,551115),(587201,903055)):check(d,b,literal('twentyHeldoutPairs'))
assert classes[-1]==25559
for m,r,b,ps in literal('twentyRestrictedRows'):
 check(r,b,ps)
 for _,l,s in ps:assert l*m%M==s*m%M==0
result=dict(sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in src},field_period=len(powers),direct_negative_classes=len(logs),agreement_classes=len(shifts),heldout_checks=2,proper_subfield_rows=len(literal('twentyRestrictedRows')),four_upper_bound_classes=len(set(classes)))
print(json.dumps(result,indent=2))
