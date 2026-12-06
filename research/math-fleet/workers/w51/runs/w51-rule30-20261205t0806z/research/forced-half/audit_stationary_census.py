"""Exhaust original nonnegative integers and check the entire permitted return orbit at k=1,2."""
import json

def run(n,k):
    word=[]
    for _ in range(k):
        x=3*n+1
        d=(x&-x).bit_length()-1
        if n==0 or n&2 or d not in (3,5,7,9):
            return None
        word.append(d)
        for _ in range(d+1):
            n=(n>>1)^(n|(n<<1))
    return tuple(word)

def count(k):
    groups={}
    for seed in range(1<<(10*k)):
        word=run(seed,k)
        if word is not None:
            groups[word]=groups.get(word,0)+1
    assert len(groups)==4**k and sum(groups.values())==85**k
    for word,n in groups.items():
        assert n==2**(10*k-sum(d+1 for d in word))
    return {','.join(map(str,key)):n for key,n in sorted(groups.items())}

print(json.dumps({str(k):count(k) for k in (1,2)},sort_keys=True))
