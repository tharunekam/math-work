from core_scout import *
M=json.load(open('integral-reps.json'));left=[];counts=Counter();receipt=[]
for S in M:
 C=cores(S);eligible=[v for v,fs in r['rs'][0]if any(not(f&~S)for f in fs)]
 parity=lambda v:sum((x%2)<<i for i,x in enumerate(v))
 rank=brank([parity(v)for v in eligible if not selected_rel_for_core(v,C)])
 if rank==S.bit_count()-4:
  left.append(S)
  assert not C and S&4831855326==4831855326 and not(S&~8801193576191)
  Pr=[v for v in eligible if v[1]or v[7]]
  assert len(Pr)==4
  assert sorted(tuple(i for i,t in enumerate(v)if t)for v in Pr)==sorted([(2,7,9,14),(3,7,29,32),(1,6,29,32),(1,4,9,14)])
  assert all(brank([parity(x)for x in eligible if x!=v])==S.bit_count()-5 for v in Pr)
 counts[len(C),rank<S.bit_count()-4]+=1
 receipt.append([S,C,S.bit_count()-4,rank])
assert len(M)==179 and len(left)==16
json.dump({'original':receipt,'crossed':left,'forced_P_signatures':[(2,7,9,14),(3,7,29,32),(1,6,29,32),(1,4,9,14)]},open('core-checkpoint.json','w'),separators=(',',':'))
print(counts)
