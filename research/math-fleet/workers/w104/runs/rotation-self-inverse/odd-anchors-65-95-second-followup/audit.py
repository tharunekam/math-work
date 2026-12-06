import json
from pathlib import Path
from math import gcd
for r in json.loads(Path(__file__).with_name("packets.json").read_text()):
 n=r["dimension"]; p=int(r["modulus_hex"],16); A=int(r["A"]); B=int(r["B"]); Q=1<<n
 def rem(a,b):
  while a.bit_length()>=b.bit_length(): a ^= b << (a.bit_length()-b.bit_length())
  return a
 def pgcd(a,b):
  while b: a,b=b,rem(a,b)
  return a
 def mul(a,b):
  c=0
  while b:
   if b&1: c^=a
   a<<=1; b>>=1
  return rem(c,p)
 def pw(a,k):
  z=1
  while k:
   if k&1: z=mul(z,a)
   a=mul(a,a); k>>=1
  return z
 assert p.bit_length()==n+1 and p&1 and A*B==Q-1 and gcd(A,B)==1
 z=2
 for i in range(1,n+1):
  z=mul(z,z)
  if i<=n//2: assert pgcd(z^2,p)==1
 assert z==2
 for w in r["rows"]:
  d=int(w["exponent"]); y=int(w["output_hex"],16); xs=[int(x,16) for x in w["inputs_hex"]]
  assert gcd(d,Q-1)==1 and d%A==1 and d%B==B-1
  assert len(xs)==len(set(xs))==6 and all(0<=x<Q for x in xs)
  assert all(pw(x,d)^pw(x^1,d)==y for x in xs)
  print("PASS",n,A,d)
print("PASS: 2 irreducible models, 2 CRT sign classes, 12 original-field derivatives")
