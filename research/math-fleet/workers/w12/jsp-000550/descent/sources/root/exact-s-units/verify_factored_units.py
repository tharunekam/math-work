"""Verify factored field elements are S-units and their projected classes independent."""
from pathlib import Path
import sys,json,hashlib
P=Path(__file__).resolve().parent
B=P.parents[1]/'search2/ratio2-steinberg-arithmetic'
D=B/'projected-units'
sys.path.insert(0,str(B))
from verify import action_table
def rows(f):return [json.loads(x) for x in f.read_text().splitlines()]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
data=json.loads((P/'short_units.json').read_text());els=rows(D/'principals.jsonl');divs=rows(D/'divisor_rows.jsonl')
assert data['principals_sha256']==sha(D/'principals.jsonl') and data['divisor_rows_sha256']==sha(D/'divisor_rows.jsonl')
assert len(els)==589 and len(divs)==571
e=action_table()[0];probe={q:table for q,table in rows(B/'split.jsonl') if q in [22717,25873]}
assert len(probe)==2 and len(e)==36
chars={}
for p,table in sorted(probe.items()):
 out=[]
 for coords,no,fac in els:
  assert len(coords)==36 and len(table)==36
  w=[sum(x*y for x,y in zip(coords,v))%p for v in table];assert all(w)
  mask=0
  for i,z in enumerate(w):
   sym=pow(z,(p-1)//2,p);assert sym in [1,p-1]
   if sym!=1:mask^=e[i]
  out.append(mask)
 chars[p]=out
mixed=[]
for u in data['units']:
 terms=dict(u['exponent_pairs'])
 assert len(terms)==len(u['exponent_pairs']) and all(0<=j<589 and type(h)==int and h for j,h in terms.items())
 assert all(sum(h*terms.get(i,0) for i,h in row)==0 for p,j,f,row in divs)
 par=sum((h%2)<<i for i,h in terms.items());assert par==int(u['parity_mask'],16)
 bits=[]
 for p,tab in sorted(chars.items()):
  v=0
  for i,h in terms.items():
   if h%2:v^=tab[i]
  bits.append(v)
 assert bits==u['probe_characters'];mixed.append(bits[0]+2**36*bits[1])
pp={}
for x in mixed:
 while x and x.bit_length() in pp:x^=pp[x.bit_length()]
 assert x;pp[x.bit_length()]=x
assert len(pp)==19
print(json.dumps(dict(exact_factored_S_units=len(mixed),outside_prime_ideals_per_unit=len(divs),integer_zero_dot_products=len(mixed)*len(divs),projected_binary_rank=len(pp),split_prime_probes=sorted(probe),max_absolute_exponent=max(abs(h) for u in data['units'] for _,h in u['exponent_pairs']),file_sha256=sha(P/'short_units.json'),full_S_class_group_computed=False),indent=2))
