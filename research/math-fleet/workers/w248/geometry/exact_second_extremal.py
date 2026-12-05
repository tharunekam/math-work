"""Uniform second-sphere calculation for the odd trace-extremal levels tr(B^j)."""
from itertools import product
from weighted_integral_distance import weighted_distance

I=(1,0,0,1)
S=(0,-1,1,0)
T=(1,1,0,1)
Ti=(1,-1,0,1)
P=(1,0,1,1)
B=(10,3,3,1)

def mul(A,X):
    a,b,c,d=A
    x,y,z,w=X
    return a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w

def inv(A):
    a,b,c,d=A
    return d,-b,-c,a

def canonical(A):
    return A if next(z for z in A if z)>0 else tuple(-z for z in A)

def length(A):
    return weighted_distance(A,())[0]

def sphere(U,i):
    return tuple(i*a for a in U)

def sub(A,X):
    return tuple(a-b for a,b in zip(A,X))

HEX=(I,S,T,mul(T,S),P,mul(S,Ti))
STEPS=(I,S,T,Ti)
OFFSETS=sorted({canonical(mul(x,g)) for x in HEX for g in STEPS})
period=(1,1,1,0,0,0)

def layers(j,all_offsets=False):
    R=8*j
    pairs={}
    based=set()
    for shift,a,b in product(range(6),range(2),range(2)):
        base=(period[shift:]+period[:shift])*(2*j)
        seq=base if a==b else (1-base[0],)+base[1:]+(1-base[0],)
        pref=[S if a else I]
        for t in seq:
            pref.append(mul(pref[-1],T if t else P))
        H=mul(pref[-1],S) if b else pref[-1]
        if length(H)>2*R+2:
            continue
        based.add(canonical(H))
        for t in range(len(seq)):
            i=t-6*j
            if not all_offsets and abs(i)>12:
                continue
            for h,E in enumerate(OFFSETS):
                g=mul(pref[t],E)
                y=mul(inv(H),g)
                if length(g)<=R+1 and length(y)<=R+1:
                    assert abs(i)<=12
                    pairs[(shift,a,b,i,h)]=(g,y)
    return pairs,based

def summary(edges):
    adjacency={}
    for a,b in edges:
        assert a!=b
        adjacency.setdefault(a,set()).add(b)
        adjacency.setdefault(b,set()).add(a)
    left=set(adjacency)
    sizes=[]
    while left:
        stack=[left.pop()]
        k=0
        while stack:
            v=stack.pop()
            k+=1
            for x in adjacency[v]:
                if x in left:
                    left.remove(x)
                    stack.append(x)
        sizes.append(k)
    return dict(vertices=len(adjacency),unordered_pairs=len({tuple(sorted(e)) for e in edges}),
                components=len(sizes),component_sizes=sorted(sizes),ball_loss=sum(sizes)-len(sizes))

def compute():
    sample={}
    for j in (2,3,4,5,6,7):
        pairs,H=layers(j,all_offsets=True)
        es=[(canonical(g),canonical(y)) for g,y in pairs.values()]
        assert all(a[2]!=0 for pair in es for a in pair)
        sample[j]=(pairs,H,summary(es))
    A=sample[4][0]
    C=sample[5][0]
    assert A.keys()==C.keys()==sample[6][0].keys()==sample[7][0].keys()
    def template(M4,M5):
        # M_j=U_j P0 - U_{j-1} Q0. Recover Q0=M_0,P0=M_1.
        x,y=M4,M5
        for _ in range(4):
            x,y=sub(sphere(x,11),y),x
        return canonical(y+x)
    es=[]; maxq=0
    for key,e4 in A.items():
        e5=C[key]
        endpoints=[]
        for t in (0,1):
            M4,M5=e4[t],e5[t]
            assert sub(sphere(M5,11),M4)==sample[6][0][key][t]
            assert sub(sphere(sample[6][0][key][t],11),M5)==sample[7][0][key][t]
            tmp=template(M4,M5)
            maxq=max(maxq,*map(abs,tmp[4:]))
            assert tmp[2]!=0 or tmp[6]!=0
            endpoints.append(tmp)
        es.append(tuple(endpoints))
    stable=summary(es)
    assert maxq*2<1309 # U_4
    return {'checked_half_edge_templates':len(A),'max_recovered_Q_entry':maxq,
            'U4':1309,'stable_graph':stable,
            'finite_normal_form_replays':{j:{'based_conjugates':len(v[1]),'graph':v[2]} for j,v in sample.items()},
            'projective_sphere_loss':stable['ball_loss']-4,'signed_sphere_loss':2*(stable['ball_loss']-4)}

if __name__=='__main__':
    import json
    print(json.dumps(compute(),indent=2))

