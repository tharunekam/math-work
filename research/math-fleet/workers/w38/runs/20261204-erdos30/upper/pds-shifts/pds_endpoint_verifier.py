import json
results=[]
for A in [[0,1,4,10,12,17],[0,2,10,24,25,29,36,42,45]]:
 k=len(A);D=A[-1];M0=k*(k-1)+1;g=M0-D;w=g//2;L=2*w-1
 pairs=[(A[i],A[j]) for i in range(k) for j in range(i,k)]
 S={y-x for x,y in pairs if x<y};assert len(S)==k*(k-1)//2
 assert all((d in S)+(M0-d in S)==1 for d in range(1,M0))
 odd_pairs=[P for P in pairs if (P[1]-P[0])%2 and P[1]-P[0]<=L]
 rows=[];total=0
 for P in odd_pairs:
  u=P[1]-P[0];sigma=sum(P)
  eligible=sigma<D-g or sigma>D+g
  partners=[Q for Q in pairs if (Q[1]-Q[0])%2==0 and u+Q[1]-Q[0]<=L and abs(sum(Q)-sigma)>M0]
  assert eligible==(sigma<2*D-M0 or sigma>M0)
  if not eligible:assert not partners
  else:
   assert any(Q==(0,0) or Q==(D,D) for Q in partners)
   R=(D-g-sigma) if sigma<D-g else (sigma-D-g)
   near=[x for x in A if D-x<=R] if sigma<D-g else [x for x in A if x<=R]
   assert len(partners)<=len(near)*(len(near)+1)//2
   rows.append({'odd_side_pair':P,'u':u,'sum':sigma,'end_budget_R':R,'opposite_end_marks':near,'pair_capacity':len(near)*(len(near)+1)//2,'actual_partners':[{'Q':Q,'M':abs(sum(Q)-sigma)} for Q in partners]})
  total+=len(partners)
 direct=0
 for s in range(1,D+1):
  M=M0+2*s
  direct+=sum(1 for P in pairs for Q in pairs if sum(Q)-sum(P)==M and (P[1]-P[0])+(Q[1]-Q[0])<=L)
 assert direct==total
 results.append({'A':A,'g':g,'w':w,'all_short_odd_pairs':len(odd_pairs),'eligible_pairs':len(rows),'total_good_carries_above_M0':total,'endpoint_pair_capacity':sum(r['pair_capacity'] for r in rows),'eligible_details':rows})
print(json.dumps({'scope':'Targeted endpoint-position verification at w=floor(g/2) for two fixed verified PDS rulers only.','examples':results},indent=2))
