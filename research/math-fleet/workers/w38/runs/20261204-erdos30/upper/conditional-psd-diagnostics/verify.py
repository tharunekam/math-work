from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
import json, math
import numpy as np
receipt={"scope":"Finite diagnostics for the ordinary conditional-PSD cubic construction; not a Lean check or an asymptotic proof.","subset_variance_cases":0,"right_inverse_cases":[],"graph_gap_cases":[],"parameter_cases":[],"sidon_examples":[]}
for M in range(4,9):
 for r in range(1,M):
  v=[F((i*i+3*i)%7-3) for i in range(M)]
  vals=[sum(v[i] for i in S) for S in combinations(range(M),r)]
  avg=sum(vals)/len(vals); var=sum((x-avg)**2 for x in vals)/len(vals)
  rhs=F(r*(M-r),M*M*(M-1))*sum((v[i]-v[j])**2 for i in range(M) for j in range(i+1,M))
  assert var==rhs
  receipt["subset_variance_cases"]+=1
for n in [7,9,12]:
 pairs=list(combinations(range(n),2)); triples=list(combinations(range(n),3))
 b={ij:F((ij[0]*11+ij[1]*7)%13-6) for ij in pairs}
 s=[sum(b[tuple(sorted((i,j)))] for j in range(n) if i!=j) for i in range(n)]
 total=sum(b.values())
 def R(T):
  return sum(b[e] for e in combinations(T,2))/F(n-4)-sum(s[i] for i in T)/F((n-4)*(n-3))+2*total/F((n-4)*(n-3)*(n-2))
 rb={T:R(T) for T in triples}
 err=max(abs(sum(rb[tuple(sorted(ij+(z,)))] for z in range(n) if z not in ij)-b[ij]) for ij in pairs)
 assert err==0
 receipt["right_inverse_cases"].append({"n":n,"pairs":len(pairs),"triples":len(triples),"exact_max_error":str(err)})
n=40
Ftrip=[T for T in combinations(range(n),3) if T[0]+T[2]==2*T[1]]
u={T:F((T[0]+3*T[1]+5*T[2])%9-4,4) for T in Ftrip}
b=defaultdict(F)
for T,x in u.items():
 for e in combinations(T,2):b[e]+=x
s=[sum(b[tuple(sorted((i,j)))] for j in range(n) if i!=j) for i in range(n)]
total=sum(b.values()); sup=F(0)
for T in combinations(range(n),3):
 rlu=sum(b[e] for e in combinations(T,2))/F(n-4)-sum(s[i] for i in T)/F((n-4)*(n-3))+2*total/F((n-4)*(n-3)*(n-2))
 sup=max(sup,abs(rlu))
assert sup<=F(18,n-4)*max(map(abs,u.values()))
receipt["ap_norm_case"]={"n":n,"ap_triples":len(Ftrip),"actual_sup_norm":str(sup),"claimed_upper":str(F(18,n-4))}
for t,B in [(3,4),(3,8),(4,8),(6,12)]:
 n=t*B; ids=np.arange(n); dist=np.abs(ids[:,None]-ids[None,:]); dist=np.minimum(dist,n-dist)
 ker=np.maximum(1-dist/B,0); lap=B*np.eye(n)-ker
 ev=np.linalg.eigvalsh(lap); lower=B/(128*t*t)
 assert ev[1]>=lower-1e-12
 receipt["graph_gap_cases"].append({"t":t,"B":B,"n":n,"numeric_nonzero_gap":float(ev[1]),"proved_lower":lower})
K=65536
for t in [64,68,128,1000]:
 r=K*t;B=t*r*(2*r-1)//2;n=t*B;k=t*r;p=F(r,B);q=1-F(t*r*(r-1),B-1)
 checks={"integer_B_divisible_by_4":B%4==0,"n_ge_150":n>=150,"B_ge_256t2":B>=256*t*t,"p_le_quarter":p<=F(1,4),"q_ge_tp4":q>=F(t,4)*p,"conditional_cap_margin":q>=2*p+46*p*p,"psd_factor_gt_63":1/(1024*p*t*t)>63,"triple_lower_positive":F(1,4)>F(36,n-4)}
 assert all(checks.values())
 receipt["parameter_cases"].append({"t":t,"n":str(n),"k":str(k),"all_exact_checks":checks,"psd_coercivity_in_p3":str(1/(1024*p*t*t)-44)})
for A in [[0,1,4,6],[0,1,4,9,16,27,40,57]]:
 diffs=[b-a for a,b in combinations(A,2)]
 assert len(set(diffs))==len(diffs)
 assert not any(a+c==2*b for a,b,c in combinations(A,3))
 receipt["sidon_examples"].append({"A":A,"distinct_positive_differences":len(diffs),"AP_triples":0})
print(json.dumps(receipt,indent=2))
