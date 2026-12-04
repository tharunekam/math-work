import json,time,math
ranges=[];totals={'rulers':0,'odd_moduli':0,'tail_inequalities':0,'full_concentration_inequalities':0,'summed_inequalities':0,'window_inequalities':0}
for k,maxD in [(3,6),(4,12),(5,20),(6,30)]:
 local={key:0 for key in totals};t0=time.time()
 def check(A,S):
  D=A[-1];m0=k*(k-1)//2;local['rulers']+=1
  sums={A[i]+A[j]:(i,j) for i in range(k) for j in range(i,k)}
  global_good={w:0 for w in range(1,(D+1)//2+1)}
  global_lower=dict(global_good)
  series={w:[] for w in global_good}
  seen_side_pair_pairs=set()
  for M in range(D+1+D%2,2*D+2,2):
   m=(M-1)//2
   for w in series:series[w].append(None)
   C={d for d in range(1,m+1) if d in S and M-d in S}
   H={d for d in range(1,m+1) if d not in S and M-d not in S}
   r=len(C);assert len(H)-r==m-m0
   carries=[(P,sums[s+M]) for s,P in sums.items() if s+M in sums]
   q3=sum(len(set(P+Q))==3 for P,Q in carries);q4=len(carries)-q3
   assert r==2*q4+q3
   requirements=[];odd_sides=[]
   for P,Q in carries:
    assert (P,Q) not in seen_side_pair_pairs;seen_side_pair_pairs.add((P,Q))
    p=A[P[1]]-A[P[0]];q=A[Q[1]]-A[Q[0]]
    assert (p+q)%2==1
    requirements.append((p+q+1)//2)
    odd_sides.append(P if p%2 else Q)
   assert len(odd_sides)==len(set(odd_sides))
   b=[k*x-i*M for i,x in enumerate(A)]
   Qvalue=sum(h*(M-h) for h in H)-sum(c*(M-c) for c in C)
   assert 12*(k*sum(x*x for x in b)-sum(b)**2)==k*k*M*(M*(k*k-M-1)+1)+12*k*k*Qvalue
   for w in range(1,(m+1)//2+1):
    tail={c for c in C if c>=m-w+1}
    holeodd={h for h in H if h%2 and h<=2*w-1}
    G=sum(t<=w for t in requirements)
    assert G>=max(0,len(tail)-r//2)
    assert len(holeodd)+len(tail)<=w+r//2
    assert G<=sum(d%2 and d<=2*w-1 for d in S)
    if tail==C:
     assert G==q3+q4
     assert len(holeodd)<=w-q3-q4
     local['full_concentration_inequalities']+=1
    series[w][-1]=G
    global_good[w]+=G
    global_lower[w]+=max(0,len(tail)-r//2)
    local['tail_inequalities']+=1
   local['odd_moduli']+=1
  for w,G in global_good.items():
   oddS=[u for u in S if u%2 and u<=2*w-1]
   exact_cap=(k-2)*len(oddS)+sum(sum(v%2==0 and v<=2*w-1-u for v in S) for u in oddS)
   coarse_cap=(k-2)*w+w*(w-1)//2
   assert global_lower[w]<=G<=exact_cap<=coarse_cap
   local['summed_inequalities']+=1
   values=[z for z in series[w] if z is not None]
   prefix=[0]
   for z in values:prefix.append(prefix[-1]+z)
   even_caps=[sum(v%2==0 and v<=2*w-1-u for v in S) for u in oddS]
   for length in range(1,len(values)+1):
    K=(1+math.isqrt(1+8*(length-1)))//2
    cap=sum(min(length,min(k-2,K)+e) for e in even_caps)
    for start in range(len(values)-length+1):
     assert prefix[start+length]-prefix[start]<=cap
     local['window_inequalities']+=1
 def gen(a,S):
  if len(a)==k:check(a,S);return
  for x in range(a[-1]+1,maxD+1-(k-len(a)-1)):
   ds=[x-y for y in a]
   if not any(d in S for d in ds):gen(a+[x],S|set(ds))
 gen([0],set())
 for key in totals:totals[key]+=local[key]
 ranges.append({'k':k,'maximum_span':maxD,**local,'seconds':time.time()-t0})
A=[0,1,4,10,18,25]
S={A[j]-A[i] for i in range(len(A)) for j in range(i+1,len(A))}
assert len(S)==15
reuse=[{'M':M,'lower_pair':[0,1],'upper_pair':[a,a],'odd_side_length':1} for a,M in [(18,35),(25,49)]]
for row in reuse:assert sum(row['upper_pair'])-sum(row['lower_pair'])==row['M']>A[-1]
print(json.dumps({'scope':'Exact finite checks of all odd moduli D<M<=2D+1, all admissible w, and the summed capacity bound. Not a proof of Erdos30.',**totals,'ranges':ranges,'cross_modulus_reuse_example':{'A':A,'M0':31,'same_odd_side_pair':[0,1],'uses':reuse}},indent=2))
