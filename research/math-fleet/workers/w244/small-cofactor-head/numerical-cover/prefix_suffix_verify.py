"""Independent direct quotient summation for samples of the sparse suffix sweep."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import gzip, json, random, sys
import numpy as np

root=Path(__file__).resolve().parent
band=int(sys.argv[1])
original=root.parent/'a093811-h4-prefix'/'nine-residual'/f'{band}.txt.gz'
prefixes=list(map(int,gzip.decompress(original.read_bytes()).split()))
source=root/'sparse'/f'{band}.txt'
observed={int(z): int(a,16)|(int(b,16)<<64) for z,a,b in (line.split() for line in source.read_text().splitlines())}
sample=random.Random(4200+band).sample(prefixes,min(24,len(prefixes)))+[prefixes[0],prefixes[-1]]
if observed:sample+=random.Random(7000+band).sample(list(observed),min(12,len(observed)))
from budgets import alpha
scale=9**11
limits={10**d:scale*(F(3757,3000)-alpha(band)*sum(F(5,9)**j for j in range(d,9))) for d in [4,5,6]}
ok={k:v.numerator//v.denominator for k,v in limits.items()}
table=np.zeros((100,100),dtype=np.int64)
for q in range(100):
 for a in range(100):
  r=q*a%100;table[r,q]=max(table[r,q],(a//10)*(a%10))
bound=np.zeros(100,dtype=np.int64)
for r in range(100):
 pad=(r//10)*(r%10)
 if r%2:bound[r]=min(scale*8//9,scale*pad//81)
 else:
  val=max((8+(2*a)//100)*pad+4*(a//10)*(a%10) for a in range(100) if (2*a)%100==r)
  bound[r]=min(scale*88//81,scale*val//729)
q=np.arange(1,max(ok),dtype=np.int64);qn=q%100
for z in sorted(set(sample)):
 quotient=z//q;digits=np.ones(len(q),dtype=np.int64)
 while quotient.max()>0:
  digits*=np.where(quotient>0,quotient%10,1);quotient//=10
 pair=table[:,1]*digits[0]+table[:,2]*digits[1];savings=pair-np.minimum(pair,bound)
 failed=np.ones(100,dtype=bool)
 for limit,budget in ok.items():
  by_residue=np.bincount(qn[:limit-1],weights=digits[:limit-1],minlength=100).astype(np.int64)
  failed &= table @ by_residue - savings > budget
 mask=sum(1<<i for i,flag in enumerate(failed.tolist()) if flag)
 assert mask==observed.get(z,0),(z,mask,observed.get(z))
print(json.dumps({'band':band,'input_sha256':sha256(original.read_bytes()).hexdigest(),'output_sha256':sha256(source.read_bytes()).hexdigest(),'prefixes_checked':len(set(sample)),'residues_checked':len(set(sample))*100,'small_cofactor_limits':list(ok)}))
