"""Exact integer regression of the finite annulus certificate (not the asymptotic)."""
import itertools, random, math, json, platform, hashlib
S=64
rng=random.Random(991257)
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def q(a): return a[0]**2+a[0]*a[1]+a[1]**2
def normdiff(a,b): return q(sub(a,b))
def label(x):
    i,j=(v//S for v in x)
    return min(((S*a,S*b) for a in range(i-1,i+3) for b in range(j-1,j+3)),key=lambda y:(normdiff(x,y),y))
def sign(v): return max(v,(-v[0],-v[1]))
def shell(q1,q2,h):
    t=q1+q2-h*h
    return t<=0 or t*t<=4*q1*q2
counts=dict(configurations=0,diameter_edges=0,oriented_pair_tests=0,good_edge_tests=0,annulus_tests=0)
for case in range(480):
    if case%3==0:
        # Exact regular hexagon in triangular coordinates, plus center.
        r=rng.randrange(2,20)*S
        a=[(r,0),(0,r),(-r,r),(-r,0),(0,-r),(r,-r),(0,0)]
    elif case%3==1:
        # Centrally symmetric perturbed hexagon.
        r=rng.randrange(2,20)*S
        a=[(r,0),(0,r),(-r,r)]
        a=[add(x,(rng.randrange(-3,4),rng.randrange(-3,4))) for x in a]
        a=a+[(-x,-y) for x,y in a]+[(0,0)]
    else:
        a=[(2*S*x+rng.randrange(-3,4),2*S*y+rng.randrange(-3,4)) for x,y in rng.sample(list(itertools.product(range(-5,6),repeat=2)),12)]
    pairs=list(itertools.combinations(a,2)); assert min(normdiff(x,y) for x,y in pairs)>=S*S
    d=max(normdiff(x,y) for x,y in pairs)
    e=[(x,y) for x,y in pairs if normdiff(x,y)==d]
    counts['configurations']+=1;counts['diameter_edges']+=len(e)
    for (x,y),(u,v) in itertools.combinations(e,2):
        for u,v in [(u,v),(v,u)]:
            z=sub(sub(x,y),sub(u,v)); m=sub(add(x,y),add(u,v))
            assert q(m)<=q(z)
            assert normdiff(x,u)<=q(z) and normdiff(y,v)<=q(z)
            assert q(z)>=S*S
            counts['oriented_pair_tests']+=1
    for eps in (0,2,4,7): # eps/S < 1/4
        good=[(x,y) for x,y in e if max(normdiff(x,label(x)),normdiff(y,label(y)))<=eps*eps]
        vs=[sign(sub(label(x),label(y))) for x,y in good]
        assert len(set(vs))==len(vs)
        for z in vs:
            assert z!=(0,0) and shell(q(z),d,2*eps)
            counts['good_edge_tests']+=1
        bound=math.isqrt(d)//S+4
        # In triangular coords |a|,|b| <= 2|v|/sqrt(3), so twice this bound suffices.
        ann=sum(1 for i in range(-2*bound,2*bound+1) for j in range(-2*bound,2*bound+1) if (i,j)!=(0,0) and shell(S*S*q((i,j)),d,2*eps))
        assert 2*len(vs)<=ann
        counts['annulus_tests']+=1
print(json.dumps(dict(**counts,seed=991257,python=platform.python_version(),source_sha256=hashlib.sha256(open(__file__,'rb').read()).hexdigest(),status='passed',scope='Finite integer geometry and annulus enumeration only'),indent=2))
