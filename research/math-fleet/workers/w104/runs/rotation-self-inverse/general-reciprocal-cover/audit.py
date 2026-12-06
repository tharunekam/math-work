import json, math
from pathlib import Path
root=Path(__file__).resolve().parent
rows=json.loads((root/'evidence.json').read_text())
def mul(a,b,p):
 v=0
 while b:
  if b&1:v^=a
  b>>=1;a<<=1
 while v.bit_length()>=p.bit_length():v^=p<<(v.bit_length()-p.bit_length())
 return v
def power(a,e,p):
 v=1
 for bit in bin(e)[2:]:
  v=mul(v,v,p)
  if bit=='1':v=mul(v,a,p)
 return v
def pgcd(a,b):
 while b:
  while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
  a,b=b,a
 return a
num=0
for x in rows:
 n,A,B,C,p,h,g,L=[x[k] for k in ('n','A','B','C','p','h','g','L')];Q=1<<n;M=Q-1
 assert B*C==M and C%A==0 and math.gcd(A,B)==1
 a=2
 for i in range(1,n+1):
  a=mul(a,a,p)
  if i<=n//2:assert pgcd(a^2,p)==1
 assert a==2 and p.bit_length()==n+1
 assert len(set(x['points']))==6 and all((v^1) in x['points'] for v in x['points'])
 assert len(set(x['a']))==3 and all(power(v,A,p)==1 for v in x['a']) and all(power(v,B,p)==1 for v in x['ts'])
 assert ((x['a'][0]^x['a'][1]^x['a'][2])==0)==(h==2)
 for i,(a,t) in enumerate(zip(x['a'],x['ts'])):
  ti=power(t,M-1,p)
  assert mul(a,t^ti,p)==x['r']
  ri=power(x['r'],M-1,p)
  assert {mul(mul(a,t,p),ri,p),mul(mul(a,ti,p),ri,p)}==set(x['points'][2*i:2*i+2])
 assert g==1+((1<<(h-1))-1)*C**3-(1<<(h-1))*C*C and L==Q+1-C**3 and L>0 and L*L>4*g*g*Q
 for e in x['exponents']:
  d=e['d']; assert math.gcd(d,M)==1 and math.gcd(d-1,M)==A and math.gcd(d+1,M)==B and d*d%M!=1
  assert all(power(v,d,p)^power(v^1,d,p)==e['output'] for v in x['points']);num+=6
print('independent long division: four irreducible fields, ten noninvolutory exponents,',num,'derivative evaluations')
