"""Generate the reference finite index pairs and exact residue partitions for large primes."""

def pairs(parity, count):
    mask=2**64-1
    state=47
    def random():
        nonlocal state
        state=(state+0x9e3779b97f4a7c15)&mask
        z=state
        z=(z^(z>>30))*0xbf58476d1ce4e5b9&mask
        z=(z^(z>>27))*0x94d049bb133111eb&mask
        return z^(z>>31)
    ans=[]
    while len(ans)<count:
        s=2+random()%100000000
        t=2+random()%100000000
        a=s%3!=0; b=t%3!=0
        if not(a or b) or int(a!=b)==parity: continue
        if parity==0 and s%6 in (2,4) and t%6==0:continue
        ans.append((s,t))
    return ans


def compressed_column(q, pairs, g):
    cycle=[]
    a,b=0,1
    while not cycle or (a,b)!=(0,1):
        cycle.append(a)
        a,b=b,(a+b)%q
        assert len(cycle)<=2*g
    T=len(cycle)
    raw=[(cycle[s%T]+cycle[t%T]**2)%q for s,t in pairs]
    distinct=sorted(set(raw))
    ids={v:i for i,v in enumerate(distinct)}
    return T,[ids[x] for x in raw]
