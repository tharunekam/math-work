"""Maximum old spokes for nine antipode-free vertices of a regular 18-gon."""
p, g = 37, 2
assert all(pow(g,k,p)!=1 for k in range(1,36)) and pow(g,36,p)==1
def trace(k):
    return (pow(g,k%36,p) + pow(g,-k%36,p))%p
old={(2-trace(2*k))%p for k in range(1,9)}
assert len(old)==8 and 0 not in old
maximum=0
for axis in [0,1]:
    for t in range(1,p):
        if axis==0 and t in (1,p-1):
            continue
        score=sum((1+t*t-t*trace(2*i-axis))%p in old for i in range(18))
        maximum=max(maximum,score)
assert maximum==8
print("N=18",p,g,"maximum",maximum)
