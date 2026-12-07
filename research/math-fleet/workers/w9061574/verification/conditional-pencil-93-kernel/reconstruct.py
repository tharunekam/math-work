import json,re,math
from pathlib import Path
hexes='000c00001e17161d0c11001f000b00000b520000000027000023001722000c212200001b0d4d0005001d06120c0d00141900004500110025011a000000260013000f16001400050b1813102600000014004f0b00001900091a0055'
C=json.loads(Path('stripe-720-incomplete-pencil-41.json').read_text()); H=3603600
R=[(p,h,d,*C['low_log_data'][i],v&63,v>>6) for i,((p,h,d,*_),v) in enumerate(zip(C['rows'],bytes.fromhex(hexes),strict=True))]+[(5276701,42900,38,6144,957673,18998,7,0),(6715801,81900,6,3,1152353,1,2,0)]
def log(g,z,e,p):
 b=math.isqrt(e)+1;tab={pow(g,j,p):j for j in range(b)};inv=pow(g,-b,p)
 for j in range(b+1):
  if z in tab:return (j*b+tab[z])%e
  z=z*inv%p
 raise ValueError('log')
N=1;M=0;ar=[]
for p,h,d,g,a,b,c,cut in R:
 mask=(a%2+2*(b%2)) if H%h else 0;u=int(cut and mask&1!=0);v=int(cut and not u);K=9+H*u;L=1+H*v
 lo=pow(pow(2,K,p)*pow(3,L,p),41*pow(41,-1,h),p);hi=pow(pow(3 if d<0 else 2,h,p),c*pow(h,-1,41)%41,p)
 m=-pow(lo*hi,-1,p)%p;e=41*h;z=log(g,-pow(m,-1,p)%p,e,p);assert pow(g,a,p)==2 and pow(g,b,p)==3 and pow(g,z,p)*m%p==p-1
 ar.append((p,g,a,b,z,e));M+=N*((m-M)*pow(N,-1,p)%p);N*=p
labels=[];mult={}
for i in range(82):
 w=0
 for j in range(82):
  valid=[k for k,(p,g,a,b,c,e) in enumerate(ar) if (a*(9+H*i)+b*(1+H*j)-c)%e==0];w|=valid[0]<<(7*j);mult[len(valid)]=mult.get(len(valid),0)+1
 labels.append(hex(w))
assert mult=={1:2264,2:2376,3:1336,4:544,5:150,6:34,7:8,8:2,9:6,37:1,38:2,39:1}
print('93 distinct primes; covered 6724 states; CRT modulus has',len(str(N)),'digits; cover multiplicities',sorted(mult.items()))
s=Path('IncompletePencil41Data.lean').read_text().replace('IncompletePencil41','ConditionalPencil41').replace('Fin 91','Fin 93').replace('% 91,','% 93,').replace('Fin 41','Fin 82').replace('H*41','H*82');s=re.sub(r'abbrev A : ℕ := \d+',f'abbrev A : ℕ := {N}',s);s=re.sub(r'abbrev m : ℕ := \d+',f'abbrev m : ℕ := {M}',s);s=re.sub(r'abbrev H : ℕ := \d+',f'abbrev H : ℕ := {H}',s);s=re.sub(r'(?<=→ AffineFiber :=\n  !\[).*?(?=\]\n\nprivate def labels)',',\n    '.join('⟨'+', '.join(map(str,row))+'⟩' for row in ar),s,flags=re.S);s=re.sub(r'(?<=→ ℕ :=\n  !\[).*?(?=\]\n\ndef pick)',',\n    '.join(labels),s,flags=re.S);Path('ConditionalPencil41Data.lean').write_text(s)
s=Path('IncompletePencil41.lean').read_text().replace('IncompletePencil41','ConditionalPencil41').replace('Fin 41','Fin 82').replace('%41','%82').replace('/41','/82').replace('H*41','H*82').replace('+41*','+82*');Path('ConditionalPencil41.lean').write_text(s)
