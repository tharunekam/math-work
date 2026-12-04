"""Independent coordinate, square-root, real-sign, and search controls."""
import argparse
from itertools import combinations,product
import json
import subprocess
from pentagon_strata import SITES,area,squared,sqrt_in_field,sign

# Independent cyclotomic representation in Z[z]/(1+z+...+z^4).
zero=(0,0,0,0);one=(1,0,0,0);z=(0,1,0,0)
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def times(a,b):
    q=[0]*7
    for i,u in enumerate(a):
        for j,v in enumerate(b):q[i+j]+=u*v
    for i in (6,5,4):
        for j in range(i-4,i):q[j]-=q[i]
    return tuple(q[:4])
def scaled(n,a):return tuple(n*v for v in a)
powers=[one]
for _ in range(4):powers.append(times(powers[-1],z))
def bar(a):
    r=zero
    for k,v in enumerate(a):r=plus(r,scaled(v,powers[-k%5]))
    return r
trace=plus(z,bar(z)); assert times(trace,trace)==minus(one,trace)
def lift(a):return plus(scaled(a[0],one),scaled(a[1],trace))
def value(F,W):
    r=zero
    for a,b in zip(F,W):r=plus(r,times(lift(a),b))
    return r

def geometry():
    for d,x,y in [(1,(0,0),(0,0)),(1,(1,0),(0,0)),(3,(1,2),(0,-1)),(7,(-2,1),(4,3))]:
        t=plus(lift(x),times(z,lift(y)))
        points={p:plus(scaled(d,powers[p[0]]),times(t,powers[p[1]])) for p in SITES}
        W=(scaled(d*d,one),scaled(d,lift(x)),scaled(d,lift(y)),times(t,bar(t)))
        for p,q in combinations(SITES,2):
            v=minus(points[p],points[q]);assert times(v,bar(v))==value(squared(p,q),W)
        for p,q,r in combinations(SITES,3):
            a=minus(points[p],points[r]);b=minus(points[q],points[r]);
            assert minus(times(bar(a),b),times(a,bar(b)))==times(minus(z,bar(z)),value(area(p,q,r),W))
        print(json.dumps({'coordinate_parameter':[d,x,y],'distinct_sites':len(set(points.values())),
            'squared_pairs_checked':300,'triple_areas_checked':2300}))

def field_controls():
    # With |a|,|b|<=100, at each embedding |a+b*T|<262, hence a
    # root u+v*T of any square has both conjugates of magnitude <17.
    # Thus |v|<34/sqrt(5)<16 and |u|<17+16*0.62<27.
    squares={ (x*x+y*y,2*x*y-y*y) for x in range(-27,28) for y in range(-16,17)}
    total=0;count=0
    for a,b in product(range(-100,101),repeat=2):
        f=(a,b);r=sqrt_in_field(f)
        assert (r is not None)==(f in squares)
        if r is not None:assert (r[0]*r[0]+r[1]*r[1],2*r[0]*r[1]-r[1]*r[1])==f;count+=1
        # Isolate sqrt(5) using integer rational bounds checked by squaring.
        lo,hi=2236067977,2236067978;den=10**9;assert lo*lo<5*den*den<hi*hi
        l=(2*a-b)*den+b*lo;u=(2*a-b)*den+b*hi
        if f==(0,0):assert sign(f)==0
        else:assert l*u>0 and sign(f)==(1 if l>0 else -1)
        total+=1
    print(json.dumps({'field_elements_checked':total,'squares':count,'chosen_embedding_signs':total}))

def scanner(binary):
    # 25 labels represent 16 sites; steps 1 and 2 of the abstract cyclic
    # metric get the same color. These controls test the combinatorial solver.
    sites=[*range(16),*([0]*9)]
    def color(i,j):
        k=(sites[i]-sites[j])%16;d=min(k,16-k);return d if d<=1 else d-1
    for collinear in (False,True):
        data=['8 1',*(f'{i} 0 0 0 0 0 0 0' for i in range(8)),f'{int(not collinear)} 0 0 0 0 0 0 0',
              ' '.join(str(color(i,j)) for i,j in combinations(range(25),2)),
              ' '.join('0' for _ in combinations(range(25),3)),'1 1 0 0 0 0 0 0 0']
        proc=subprocess.run([binary],input='\n'.join(data)+'\n',text=True,capture_output=True,check=True)
        assert ('CANDIDATE' in proc.stdout)==(not collinear)
        print(json.dumps({'all_triples_forbidden':collinear,'outcome':proc.stdout.strip().splitlines()}))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('binary');a=p.parse_args();geometry();field_controls();scanner(a.binary)
