"""Check the observed repetition deadline in original finite-row trajectories."""
import json

def step(n):
    return (n>>1)^(n|(n<<1))

def first_blocks(n):
    out=[]
    for _ in range(40):
        if not n:
            break
        c=(n>>1)&1
        m=3*n+(-1 if c else 1)
        d=(m&-m).bit_length()-1
        if d<3 or d%2==0:
            break
        out.append((d,c))
        for _ in range(d+1):
            n=step(n)
    return out

tests=0
repeated=0
for n in range(1,65537):
    words=first_blocks(n)
    for length in range(1,len(words)+1):
        pattern=words[:length]
        width=sum(d+1 for d,_ in pattern)
        copies=1
        while words[copies*length:(copies+1)*length]==pattern:
            copies+=1
        assert (copies-1)*width<=n.bit_length()-1+width
        tests+=1
        repeated+=copies>1
print(json.dumps(dict(finite_seeds=65536,checked_nonempty_cycles=tests,repeated_prefixes=repeated),sort_keys=True))
