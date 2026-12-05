import re,itertools,hashlib,math,pathlib,json
root=pathlib.Path(__file__).resolve().parent
def is_prime(n):
 return n>=2 and all(n%k for k in range(2,math.isqrt(n)+1))
orders={p for p in range(211,314) if is_prime(p)}
prime=sorted(orders)
for p in range(2,math.isqrt(313)+1):
 if is_prime(p):
  m=p*p
  while m<=313:
   if m>=211:orders.add(m)
   m*=p
proper=sorted(orders-set(prime));assert proper==[243,256,289] and len(prime)==19
rosters=[]
for q in proper:
 f=root/("PhaseInteger"+str(q)+".lean");b=f.read_bytes();text=b.decode();m=re.search(r"marks\s*:\s*List\s+ℕ\s*:=\s*\[([^\]]*)\]",text,re.S);assert m
 a=[int(s.strip()) for s in m[1].split(",")];assert len(a)==len(set(a))==q and a==sorted(a)
 assert a[0]>=1 and a[-1]<=(q-1)**2-5
 dif=[y-x for x,y in itertools.combinations(a,2)];sums=[x+y for x,y in itertools.combinations_with_replacement(a,2)];assert len(set(dif))==len(dif) and len(set(sums))==len(sums)
 rosters.append({"q":q,"lean_sha256":hashlib.sha256(b).hexdigest(),"marks":len(a),"first_mark":a[0],"last_mark":a[-1],"checked_differences":len(dif),"checked_sums":len(sums)})
intervals=[(q,(q-1)**2-5,q*q-6) for q in sorted(orders)]
measured=[n for n in range(intervals[0][1],intervals[-1][2]+1) if math.isqrt(n+5)+1 in orders]
assert all(hi-lo+1==2*q-1 for q,lo,hi in intervals)
assert [n for q,lo,hi in intervals for n in range(lo,hi+1)]==measured
print(json.dumps({"primes":prime,"proper_powers":proper,"integer_source_rosters":rosters,"square_bands":intervals,"number_of_distinct_lengths":len(measured),"previous_kernel_interval":[20,39595],"disjoint_from_previous":measured[0]>39595,"method":"Directly parse the three Lean lists, test all unordered sums and all positive differences, and check every candidate length with integer square root."}))
