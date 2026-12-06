"""Search original seed bits. No bound on unobserved higher bits is used."""
import json

PAIRS={(2,2),(2,4),(2,5),(3,3),(3,5),(4,5),(5,2),(5,3),(5,5)}
def tick(n):
    return (n>>1)^(n|(n<<1))
def move(t,q,bit):
    if t==0:
        return None if bit else 10
    if t%2 and not bit:
        return None
    prev,age=divmod(q-10,10)
    if bit:
        return q+1 if age<9 else None
    g=(age+1)//2
    if age%2!=1 or g<2 or g>5 or (prev and (prev+1,g) not in PAIRS):
        return None
    return 10+10*(g-1)
def census(cap):
    nodes=longest=0
    def visit(t,q,x,w):
        nonlocal nodes,longest
        nodes+=1
        longest=max(longest,t)
        for v in (0,1):
            if w+v>cap:
                continue
            n=x+(v<<t)
            y=n
            for _ in range(t):
                y=tick(y)
            nxt=move(t,q,y&1)
            if nxt is not None:
                visit(t+1,nxt,n,w+v)
    visit(0,10,0,0)
    return nodes,longest
print(json.dumps({str(k):census(k) for k in (8,16,24,32)},sort_keys=True))
