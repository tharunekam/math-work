"""Independent exact replay using integer masks, not positions marked by an array sieve."""
import hashlib,json,math
from pathlib import Path


def prime(p):
    return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))


def make_rules(packet):
    return sorted({p for p in range(17,998) if prime(p)} | {p for _,_,p in packet['exceptions_t_shift_prime']})


def templates(width,ps,W,D):
    result=[]
    for p in ps:
        assert prime(p) and p<=16381 and math.gcd(W,p)==1
        inv=pow(W,-1,p)
        base=0
        for k in D:
            r=k*inv%p
            assert (W*r)%p==k%p
            base|=1<<r
        span=p
        for _ in range((width//p+3).bit_length()):
            base|=base<<span
            span*=2
        result.append((p,base))
    return result


def verify(packet):
    lo,hi,W=packet['lower_exclusive'],packet['upper_inclusive'],packet['wheel']
    assert (lo,hi,W)==(10**13,2*10**13,360360)
    first,last=lo//W+1,hi//W
    D=packet['shifts']; assert set(D)=={1,2,3,4,5,6,8,9,10,12,18,20,24}
    assert all(W%d==0 and 4*sum(d%i==0 for i in range(1,d+1))>d+2 for d in D)
    for t,d,p in packet['exceptions_t_shift_prime']:
        assert first<=t<=last and d in D and prime(p) and 997<p<=16381
        assert (W*t-d)%p==0 and (d*p)**2<W*t-d
    ps=make_rules(packet); exceptional=[];blocks=0
    full=templates(65536,ps,W,D)
    for start in range(first,last+1,65536):
        width=min(65536,last-start+1);target=(1<<width)-1
        available=full if width==65536 else templates(width,ps,W,D)
        small=0;all_hits=0
        for p,tile in available:
            v=tile>>(start%p); all_hits|=v
            if p<=997: small|=v
        missing=target&~small
        while missing:
            bit=missing&-missing
            exceptional.append(start+bit.bit_length()-1);missing^=bit
        assert all_hits & target==target
        blocks+=1
    assert exceptional==[t for t,_,_ in packet['exceptions_t_shift_prime']]
    return dict(first_multiplier=first,last_multiplier=last,multipliers=last-first+1,blocks=blocks,
                small_primes=len([p for p in ps if p<=997]),extra_primes=len([p for p in ps if p>997]),
                maximum_prime=max(ps),remaining_after_997=len(exceptional),remaining_after_all=0)

if __name__=='__main__':
    data=Path(__file__).with_name('doubling-certificate.json').read_bytes()
    report=verify(json.loads(data));report['certificate_sha256']=hashlib.sha256(data).hexdigest()
    report['status']='external arithmetic replay; kernel verification pending'
    print(json.dumps(report,indent=2))
