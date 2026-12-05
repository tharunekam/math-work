from collections import Counter
def rowwords(data,sel):
 words=[];A=[];B=[]
 for s in range(0,len(data),256):
  group=data[s:s+256];f=Counter(v for off,row in enumerate(group) if s+off not in sel for v in row);order=sorted(f,key=lambda v:(-f[v],v));a,c=order[:32],order[32:96]
  A.append(sum(v<<(11*j) for j,v in enumerate(a)));B.append(sum(v<<(11*j) for j,v in enumerate(c)))
  code={v:(i*2,6) for i,v in enumerate(a)}|{v:(i*4+1,8) for i,v in enumerate(c)}
  for k,row in enumerate(group):
   if s+k in sel:words.append(0);continue
   w=1
   for v in reversed(row):
    x,d=code.get(v,(4*v+3,13));w=(w<<d)|x
   words.append(w)
 return words,A,B
