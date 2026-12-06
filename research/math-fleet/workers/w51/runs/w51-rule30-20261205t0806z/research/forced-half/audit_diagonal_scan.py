"""Compare the online packed antidiagonal with independently evolved physical rows."""
import json

def step(x):
    return (x>>1)^(x|(x<<1))

def emit(t,v,p,q):
    mask=(1<<(t+1))-1
    y=(v|((p|(q<<1))<<1))&mask
    shift=1
    while shift<=t:
        y=(y^(y<<shift))&mask
        shift*=2
    return y

checks=0
for n in range(4096):
    rows=[n]
    for _ in range(40):
        rows.append(step(rows[-1]))
    p=q=0
    for t,r in enumerate(rows):
        frame=emit(t,r&1,p,q)
        for j in range(t+1):
            assert ((frame>>j)&1)==((rows[t-j]>>j)&1)
            checks+=1
        q,p=p,frame
print(json.dumps(dict(seeds=4096,horizon=41,compared_cells=checks),sort_keys=True))
