"""Exact bit-parallel finite record/paired-gate count for the singleton right front."""
from pathlib import Path
import argparse,json
a=argparse.ArgumentParser()
a.add_argument('rank',type=int);a.add_argument('output',type=Path)
a.add_argument('lags',nargs='*',type=int,default=[1,4,8,4096,4100,8192,65536,262140,262144,262148])
v=a.parse_args();R=v.rank;T=1<<R;U=(1<<T)-1
def rotate(x,k):
 k%=T
 return ((x>>k)|((x&((1<<k)-1))<<(T-k))) if k else x
def window(word,n):
 block=1;offset=0;value=0
 while n:
  if n&1:value^=rotate(word,offset);offset+=block
  word^=rotate(word,block);block*=2;n//=2
 return value
cols=[U]
while True:
 force=cols[-1]|(cols[-2] if len(cols)>1 else 0)
 if force.bit_count()%2:break
 bits=(force<<1)&U
 for s in range(R):bits^=(bits<<(1<<s))&U
 cols.append(bits)
for j,w in enumerate(cols):
 forcing=(cols[j-1] if j>=1 else 0)|(cols[j-2] if j>=2 else 0)
 assert rotate(w,1)==(w^forcing)
e=[next(j for j,w in enumerate(cols) if ((w>>(1<<r))^w)&1) for r in range(R)]
white=U
for i in range(len(cols)//2):white&=U^rotate(cols[2*i+1],i)
out={'rank':R,'period':T,'verified_columns':len(cols),'records':e,'single_full_odd_gate_candidates':white.bit_count(),'lags':{}}
for d in v.lags:
 live=U;passive=U;odd=U;effective=0;steps=[]
 for r,j in enumerate(e):
  if j%2:
   H=U;Q=rotate(cols[j],j//2);odd&=U^Q
  else:
   H=rotate(window(U^cols[j-1],d),j//2)
   Q=rotate(window(cols[j]|cols[j-1],d),j//2)
  assert rotate(H,1<<r)==H and rotate(Q,1<<r)==Q^H
  kills=(live&H&Q).bit_count()
  live&=U^(H&Q);passive&=U^Q
  steps.append({'record':j,'active_before_rejection':(live&H).bit_count()+kills,'active_rejected':kills,'remaining_adaptive':live.bit_count(),'remaining_all_gates':passive.bit_count()})
 truepair=white&rotate(white,d)
 assert (truepair & (U^passive))==0
 out['lags'][str(d)]={'odd_only':odd.bit_count(),'adaptive_survivors':live.bit_count(),'all_gate_survivors':passive.bit_count(),'full_odd_pair_candidates':truepair.bit_count(),'steps':steps}
v.output.write_text(json.dumps(out,indent=2)+'\n')
for d,x in out['lags'].items():print(d,x['odd_only'],x['adaptive_survivors'],x['all_gate_survivors'],x['full_odd_pair_candidates'])
