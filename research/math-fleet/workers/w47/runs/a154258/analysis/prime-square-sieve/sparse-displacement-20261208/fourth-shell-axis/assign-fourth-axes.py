"""Count distinct fourth-shell offsets with an exact parity-preserving screened axis witness."""
from hashlib import sha256
from pathlib import Path
import json,sys
s=Path(sys.argv[1]);source=Path(sys.argv[2]);out=Path(sys.argv[3])
root=next(r for r in json.loads((source/"proth-simultaneous.json").read_bytes()) if r["B"]==128)
m=int(root["m"]);sq=m*m
assert 0<int(root["k"])<2**root["a"] and m==int(root["k"])*2**root["a"]+1 and pow(root["w"],(m-1)//2,m)==m-1
f=[0,1]
while f[-1]<=sq:f.append(f[-1]+f[-2])
def parse(path,pow_):
    if not path:return {}
    table={};seen=[]
    for line in Path(path).read_text().splitlines():
        i,k,D,p,tests=map(int,line.split());seen.append(i)
        assert i>=2 and tests>=0 and f[i]**pow_<=2*m
        if k:
            assert k!=i and k>=2 and f[i]%2==f[k]%2 and f[k]**pow_-f[i]**pow_==D!=0 and p==sq-D and p>2 and p%2
            table[i]=(k,p)
        else:assert D==0==p
    assert seen==list(range(2,next(i for i in range(2,len(f)) if f[i]**pow_>2*m)))
    return table
squares=parse(s,2);ordinary=parse(sys.argv[4],1) if len(sys.argv)>4 else {}
covered=set();by={};h=sha256();eligible_pairs=0
for j in range(2,len(f)):
    y=f[j]**2
    if 1+y>2*m:break
    for i in range(2,len(f)):
        u=f[i]+y
        if u>2*m:break
        if not(f[i]%2 or f[j]%2):continue
        eligible_pairs+=1
        if u in covered:continue
        if j in squares:t,p=squares[j];k=i
        elif i in ordinary:k,p=ordinary[i];t=j
        else:continue
        n=sq+u;assert n==p+f[k]+f[t]**2 and (f[k]%2 or f[t]%2) and sq<n<(m+1)**2 and n>450
        covered.add(u);by[p]=by.get(p,0)+1
        h.update(f"{u},{i},{j},{k},{t},{p}\n".encode())
assert sum(by.values())==len(covered) and eligible_pairs==902973
record={"root":str(m),"all_eligible_pairs":eligible_pairs,"all_eligible_distinct_offsets":902023,
        "positive_squared_indices":len(squares),"positive_ordinary_indices":len(ordinary),"distinct_candidate_primes":len(by),
        "distinct_original_offsets_with_screened_witness":len(covered),"remaining_offsets":902023-len(covered),
        "witness_sha256_in_j_then_i_order":h.hexdigest(),"screening":"GMP probable prime testing, exact primality requires a separate certificate",
        "candidate_counts":[{"p":str(p),"count":v} for p,v in sorted(by.items(),key=lambda item:(-item[1],item[0]))],"exit":0}
out.write_text(json.dumps(record,indent=2)+"\n")
print("original distinct witnesses",len(covered),"of 902023; distinct candidates",len(by),"eligible given pairs",eligible_pairs,flush=True)
