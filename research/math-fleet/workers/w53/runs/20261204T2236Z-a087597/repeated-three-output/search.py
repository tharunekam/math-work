from math import isqrt
from pathlib import Path
from hashlib import sha256
import json, sys, time
sys.set_int_max_str_digits(0)

def delta(m):
    digits=list(map(int,str(m)))
    return int('0'+''.join(str(abs(a-b)) for a,b in zip(digits,digits[1:])))

def prefix_tail(a,k):
    d=a; suffix=''
    for _ in range(k-1):
        d=d+5 if d<5 else d-5
        suffix+=str(d)
    options=[v for v in (d-6,d+6) if 0<=v<=9]
    return None if not options else suffix+str(options[0])

def search(cap):
    hits=[];tested=candidates=0;lengths=0
    ten=1
    for k in range(1,cap+1):
        X=10*ten;j=(X-1)//3;q=j*(j+1)//2
        assert str(q)=='5'*(k-1)+'6'+'1'*(k-1)
        for a in range(1,10):
            tail=prefix_tail(a,k)
            if tail is None:continue
            p=int(str(a)+tail); shift=a*10**(k+1)
            for h in range(2*k+1):
                # All m with this leading word have the same suffix width k−1.
                lo=p*ten;hi=lo+ten-1;disc=8*hi+1
                n=(isqrt(disc)-1)//2;m=n*(n+1)//2;tested+=1
                if m>=lo:
                    candidates+=1
                    if delta(m)==q:
                        hits.append(dict(k=k,input_length=2*k+h,index=n,input=m,output=q))
                p += shift;shift *= 10
        lengths+=2*k+1;ten=X
    return dict(max_k=cap,input_lengths='2k..4k inclusive',length_pairs=lengths, admissible_prefixes=tested,actual_triangular_prefix_matches=candidates,exact_hits=hits)

if __name__=='__main__':
    start=time.monotonic();v=search(int(sys.argv[1]));v['elapsed_seconds']=round(time.monotonic()-start,3);v['source_sha256']=sha256(Path(__file__).read_bytes()).hexdigest();print(json.dumps(v,indent=2))
