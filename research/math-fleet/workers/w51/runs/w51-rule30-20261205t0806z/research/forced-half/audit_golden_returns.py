"""Direct Rule 30 check of the local golden-return implications, independent of Lean."""
import json

def tick(n):
    return (n>>1)^(n|(n<<1))

def block(n):
    switch=bool(n&2)
    m=3*n+(-1 if switch else 1)
    return (m&-m).bit_length()-1,switch

cases=switched=stationary=0
for n in range(1,65537):
    depth,on=block(n)
    y=n
    read=[]
    states=[]
    for t in range(depth+4):
        read.append(y&1)
        states.append(y)
        y=tick(y)
    if not all(read[::2]) or any(not read[t] and not read[t+2] for t in range(1,len(read)-2,2)):
        continue
    assert depth>=3 and depth%2==1
    if on:
        assert depth==3 and read[:4]==[1,0,1,1]
        switched+=1
    else:
        assert (states[depth+1]&2)==0
        stationary+=1
    cases+=1
print(json.dumps(dict(seed_limit=65536,local_premises=cases,switched=switched,stationary=stationary),sort_keys=True))
