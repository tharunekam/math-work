"""Verify the short witnesses and the forced degrees by direct integer convolution."""
from pathlib import Path

base=Path(__file__).resolve().parent
H=14

def product(raw,n):
    p=[1]+[0]*n
    for w,s in enumerate(raw,1):
        prev=p.copy()
        for k,c in enumerate(s,1):
            v=1 if c=="+" else -1
            for d in range(k*w,n+1):
                p[d]+=prev[d-k*w]*v
    return p

seen=set()
for line in (base/"witnesses.txt").read_text().splitlines():
    mask,length,visits,rows=line.split()
    mask=int(mask);length=int(length)
    assert mask not in seen
    seen.add(mask)
    raw=rows.split("/")
    assert len(raw)==9 and all(set(s)<=set("+-") and len(s)==length//w for w,s in enumerate(raw,1))
    assert sum((c=="-")<<i for i,c in enumerate(raw[0][:4]))==mask
    assert all(abs(c)<=1 for c in product(raw,length))
    assert length==(6 if mask in (10,15) else H)
assert seen==set(range(16))

# Products of the forced partial rows, before the free degree-n entries are assigned.
partial=["----"]+[""]*8
for n,offset in zip(range(2,8),(-1,-2,-3,-3,-5,-5)):
    actual=product(partial,n)[n]
    assert actual==offset
    active=[w for w in range(1,10) if n%w==0 and not(w==1 and n<=4)]
    admissible=[]
    for mask in range(1<<len(active)):
        coefficient=offset+len(active)-2*mask.bit_count()
        if abs(coefficient)<=1:
            admissible.append(mask)
    if n<7:
        assert admissible==[0]
        for w in active:partial[w-1]+="+"
    else:
        assert not admissible and active==[1,7]
print("direct convolution verified 14 degree-14 witnesses and 2 degree-6 witnesses")
print("every step of the sharp degree-7 forced-sign contradiction verified")
