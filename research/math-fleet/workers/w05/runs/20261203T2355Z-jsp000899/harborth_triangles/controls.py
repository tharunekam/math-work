"""Coordinate, arithmetic, and physical cluster-incompleteness controls."""
from itertools import combinations,product
import argparse,json,subprocess
import strata as H

# Z[z]/Phi12(z). z=exp(i*pi/6). Real sqrt(3)=z+z^-1, i=z^3.
zero=(0,0,0,0);one=(1,0,0,0);z=(0,1,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(k,a):return tuple(k*x for x in a)
def mul(a,b):
    q=[0]*7
    for i,u in enumerate(a):
        for j,v in enumerate(b):q[i+j]+=u*v
    for i in (6,5,4):q[i-2]+=q[i];q[i-4]-=q[i]
    return tuple(q[:4])
powz=[one]
for _ in range(11):powz.append(mul(powz[-1],z))
assert mul(powz[-1],z)==one
I=powz[3];sqrt3=add(z,powz[-1]);assert mul(sqrt3,sqrt3)==scale(3,one) and mul(I,I)==scale(-1,one)
def bar(a):
    q=zero
    for j,c in enumerate(a):q=add(q,scale(c,powz[-j%12]))
    return q
def lift(a):return add(scale(a[0],one),scale(a[1],sqrt3))
def coordinate(a):return add(lift(a[0]),mul(I,lift(a[1])))
def value(f,W):
    q=zero
    for a,w in zip(f,W):q=add(q,mul(lift(a),w))
    return q

def geometry():
    for d,x,y in [(1,(0,0),(0,0)),(1,(1,0),(0,0)),(3,(-2,1),(4,-1)),(7,(2,3),(-3,1))]:
        t=add(lift(x),mul(I,lift(y)));P={q:add(scale(d,coordinate(H.A[q[0]])),mul(t,coordinate(H.B[q[1]]))) for q in H.SITES}
        W=(scale(d*d,one),scale(d,lift(x)),scale(d,lift(y)),mul(t,bar(t)))
        for p,q in combinations(H.SITES,2):
            a=sub(P[p],P[q]);assert mul(a,bar(a))==value(H.squared(p,q),W)
        for p,q,r in combinations(H.SITES,3):
            a=sub(P[p],P[r]);b=sub(P[q],P[r]);assert sub(mul(bar(a),b),mul(a,bar(b)))==mul(scale(2,I),value(H.area(p,q,r),W))
        print(json.dumps({'parameter':[d,x,y],'physical_sites':len(set(P.values())),'pairs':276,'triples':2024}))

def ring():
    # When both coordinates of a+b*sqrt(3) have absolute value at most
    # 100, each conjugate has magnitude <274. Thus for a square, both
    # conjugates of its root have magnitude <17, forcing |u|<17,|v|<10.
    squares={(u*u+3*v*v,2*u*v) for u in range(-17,18) for v in range(-10,11)}
    count=0
    for a,b in product(range(-100,101),repeat=2):
        f=(a,b);r=H.root(f);assert (r is not None)==(f in squares)
        if r is not None:assert H.mul(r,r)==f;count+=1
        den=10**9;lo=1732050807;hi=1732050808;assert lo*lo<3*den*den<hi*hi
        left=a*den+b*lo;right=a*den+b*hi
        if f!=(0,0):assert left*right>0 and H.sign(f)==(1 if left>0 else -1)
        else:assert H.sign(f)==0
    print(json.dumps({'field_sign_and_square_cases':40401,'squares':count}))

def graph(binary,duplicate,complete,forbid=False):
    reps=list(range(24))
    if duplicate:reps[3]=1
    allsites=sorted(set(reps))
    if complete:
        eq={reps[i] for i in range(0,24,3)};small=sorted(eq)
        small += [i for i in allsites if i not in eq][:16-len(small)]
    else:small=allsites[:16]
    assert len(set(small))==16
    clusters=[{reps[i] for i in range(j,24,3)} for j in range(3)]
    assert all(len(q)==8 for q in clusters)
    assert any(q<=set(small) for q in clusters)==complete
    ids={p:i for i,p in enumerate(small)}
    def color(p,q):
        a,b=reps[p],reps[q]
        if a==b:return 0
        if a in ids and b in ids:
            k=(ids[a]-ids[b])%16;d=min(k,16-k);return d if d<=1 else d-1
        if a in ids:return 8+ids[a]
        if b in ids:return 8+ids[b]
        return 25
    lines=['26 1',*(f'{i} 0 0 0 0 0 0 0' for i in range(26)),f'{int(not forbid)} 0 0 0 0 0 0 0',
        ' '.join(str(color(p,q)) for p,q in combinations(range(24),2)), ' '.join('0' for _ in combinations(range(24),3)), '1 1 0 0 0 0 0 0 0']
    pr=subprocess.run([binary],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
    assert ('CANDIDATE' in pr.stdout)==(not complete and not forbid)
    print(json.dumps({'duplicate_physical_label':duplicate,'complete_physical_cluster':complete,
        'forbid_every_triple':forbid,'synthetic_seven_color_subset_detected':('CANDIDATE' in pr.stdout)}))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('binary');a=p.parse_args();geometry();ring()
    for dup,com in product((True,False),repeat=2):graph(a.binary,dup,com)
    graph(a.binary,False,False,True)
