import itertools,json,time
def fold(t,M):
 t%=M
 return min(t,M-t)
def allowed_loop(c,H,M):
 return fold(2*c,M) not in H|{c}
def allowed_pair(c,d,H,M):
 return c!=d and fold(c+d,M) not in H|{c,d} and fold(c-d,M) not in H|{c,d}
def actual_partition(A,M):
 pairs=[[] for _ in range(M)]
 for a in A:
  for b in A:
   if a!=b:pairs[(a-b)%M].append((a,b))
 if any(len(p)>2 for p in pairs[1:]):return None
 m=(M-1)//2
 C={c for c in range(1,m+1) if len(pairs[c])==2}
 H={h for h in range(1,m+1) if len(pairs[h])==0}
 mate={}
 for c in C:
  (x,y),(u,v)=pairs[c]
  if len({x,y,u,v})==3:
   mate[c]=c
   assert allowed_loop(c,H,M)
  else:
   assert len({x,y,u,v})==4
   d=fold(x-u,M)
   assert d in C and allowed_pair(c,d,H,M)
   mate[c]=d
 assert all(mate[mate[c]]==c for c in C)
 return {'double_classes':len(C),'singletons':sum(mate[c]==c for c in C)}
ranges=[];total=accepted=0
for M in range(5,22,2):
 cases=ok=0;t0=time.time()
 for k in range(2,7):
  if k*(k-1)>2*(M-1):continue
  for rest in itertools.combinations(range(1,M),k-1):
   cases+=1;total+=1
   result=actual_partition((0,)+rest,M)
   if result is not None:ok+=1;accepted+=1
 ranges.append({'M':M,'subsets_containing_zero_checked':cases,'profiles_with_nonzero_multiplicity_at_most_two':ok,'seconds':time.time()-t0})
families=[]
for k in range(5,51):
 M=k*(k-1)+1;m=(M-1)//2
 for r in range(1,(k-1)//4+1):
  C=set(range(m-r+1,m+1));H=set(range(1,2*r,2))
  assert len(C)==len(H)==r and not C&H
  R=[k]+[2 if fold(t,M) in C else 0 if fold(t,M) in H else 1 for t in range(1,M)]
  assert sum(R)==k*k and all(R[t]==R[M-t] for t in range(1,M))
  assert k-1-4*r>=0
  assert not any(allowed_loop(c,H,M) for c in C)
  assert not any(allowed_pair(c,d,H,M) for c,d in itertools.combinations(C,2))
  families.append({'k':k,'r':r,'M':M,'spectral_lower_bound':k-1-4*r})
print(json.dumps({'scope':'Finite validation of the necessary matching lemma and the exact combinatorial obstruction; not a proof of the Erdos30 root.','actual_subsets_examined':total,'cap_two_subsets_passing_matching_test':accepted,'ranges':ranges,'impossible_profiles_checked':len(families),'family_parameter_range':{'k_min':5,'k_max':50,'r_max':'floor((k-1)/4)'},'example_profiles':[f for f in families if (f['k'],f['r']) in [(5,1),(9,2),(13,3),(50,12)]]},indent=2))
