from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import gcd,lcm
D=[28,32,36,40,42,48,60]
U=lambda k:(1<<k)-1

def factors(n):
    ps=[];p=2
    while p*p<=n:
        if n%p==0:
            ps.append(p)
            while n%p==0:n//=p
        p=3 if p==2 else p+2
    if n>1:ps.append(n)
    return ps

def density(ds,count):
    mods=[U(k) for k in ds];H=lcm(*mods);phi=H
    for p in {p for m in mods for p in factors(m)}:phi=phi//p*(p-1)
    return H,Fraction(count,phi)

def closure(ds,g,seed):
    forced={seed}
    while True:
        new={k for k in ds if any(gcd(k,j)>=g for j in forced)}-forced
        if not new:return forced
        forced.update(new)
assert closure(D,6,48)==set(D)
for subset,g in (([32,48],16),([48,60],12),([36,48,60],12),(D,6)):
    assert closure(subset,g,48)==set(subset)
    L=lcm(*subset);h,r=density(subset,L);print('degrees',subset,'n',L,'common_depth_modulus',g,'smallest_noninverse_complement_weight',g+2,'inverse_density',r)
h,r=density(D,10080);assert h==1229830435634680499295295486667518408663424228943952619508675
assert r==Fraction(1,33046506009940721853568096369938438275601530880000000000)
# All classified standard noninverse direct representatives reduce to a binary
# string with fewer than k-1 ones at every relevant common degree k>=6.
for k in range(6,61):
    modulus=U(k); inv={(-(1<<j))%modulus for j in range(k)}
    for i in range(k):
        g=(1<<i)+1;ka=(1<<(2*i))-(1<<i)+1
        for x in (g,ka):
            if gcd(x,modulus)==1:
                assert x%modulus not in inv and pow(x,-1,modulus) not in inv
extra=[26,34,38,44];joint=[*D,*extra];assert gcd(h,U(44))==15
for i in (26,34,38):assert all(gcd(U(i),U(k))==3 for k in joint if k!=i)
u=U(44);bl=1+(1<<11)+(1<<22);reps=[u-1,bl,pow(bl,-1,u)];A={(x<<i)%u for x in reps for i in range(44)};assert len(A)==132
from collections import Counter
assert Counter(x%15 for x in A)=={7:33,11:33,13:33,14:33}
count=10080*33*(13*25)*(17*33)*(19*37);j,r=density(joint,count);assert lcm(*joint)==465585120
assert r==Fraction(37,3744878853794398944302796247649567898233264778655018057173231258321725423616000000000000)
print('joint_degree',lcm(*joint),'compatible_residues',count,'unit_density',r)
