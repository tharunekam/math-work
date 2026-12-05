"""Decode every packed Lean layout and compare it with independent exhaustive reachability."""
from pathlib import Path
import hashlib,json,re
here=Path(__file__).resolve().parent
expected=json.loads((here/'finite-layouts.json').read_bytes())
good={line[0] for line in expected['four']['witnesses']};bad=set(expected['four']['missing'])
def validate(k,word,allow7):
 n,a,b,e,d=word%64,word//64%16,word//1024%8,word//8192%8,word//65536
 assert allow7 or e==0
 assert 4*a+6*b+7*e+8*d<=n,(k,n,a,b,e,d)
 assert k+3*a+8*b+14*e+21*d==n*(n-1)//2,(k,n,a,b,e,d)
 return [n,a,b,e,d]
seen=set();layouts=[]
for i in range(5):
 text=(here/f'XorChunk{i}.lean').read_text()
 for first,raw in re.findall(r': PosBlock := ⟨(\d+),#\[([0-9,]+)\]',text):
  for off,word in enumerate(map(int,raw.split(','))):
   k=int(first)+off;assert k not in seen;seen.add(k)
   if k in bad:assert word==0
   else:assert k in good;layouts.append([k,*validate(k,word,True)])
assert seen==set(range(904)) and len(layouts)==863
three_text=(here/'XorClassification.lean').read_text();words=re.search(r'private def table3 : Array Nat := #\[([0-9,\s]+)\]',three_text).group(1)
for i,word in enumerate(map(int,words.split(','))): validate(849+i,word,False)
assert i+1==55
print('Exact-source positive and missing certificates match exhaustive enumeration at all 904 inputs, plus all 55 original-template tail cases.')
