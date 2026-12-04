"""Ensure the independently replayed GP pair is exactly the pair sent to Magma."""
import ast, json, re
from pathlib import Path
from fractions import Fraction
D=Path(__file__).resolve().parents[1]/'c/ratio6/ct-conics/direct-pair'
gp=(D/'forms.gp').read_text(); mag=(D/'pairing.m').read_text()
a=lambda pat,s:ast.literal_eval(re.search(pat,s,re.M)[1])
assert 'decode := func<v | (K!v[2..16])/v[1]>;' in mag
for j,ch in enumerate('fg',1):
 x=a(r'^directForm'+str(j)+r'=(.*);$',gp); y=a(r'^'+ch+r' := P!\[decode\(v\) : v in (.*)\];$',mag)
 assert x==y and len(x)==5 and all(len(v)==16 and v[0]!=0 and all(type(k)==int for k in v) for v in x)
coeff=a(r'NumberField\(R!(\[.*?\])\)',mag)
t=re.search(r'^PAIR FIELD (.*?) disc ',(D/'receipt.txt').read_text(),re.M)[1]
c=[0]*16
for term in t.replace(' ','').replace('-','+-').split('+'):
 if not term:continue
 m=re.fullmatch(r'(-?)(\d+)?(?:\*?(y)(?:\^(\d+))?)?',term);assert m
 sg,v,y,p=m.groups();c[int(p or bool(y))]=(-1 if sg else 1)*int(v or 1)
assert coeff==c and len(c)==16
assert 'time ans := CasselsTatePairing(C,D);' in mag
print(json.dumps(dict(field_degree=15,exact_coefficient_vectors_matched=10,encoder='denominator followed by 15 ascending power-basis coordinates',pairing_bit=None),indent=2))
