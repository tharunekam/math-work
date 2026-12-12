"""Two-sided transported actual distinct-radius pinned collisions.
All configurations include the entire Cartesian cross product, not designated pairs alone.
"""
from rotation_masks import mul,conj,norm,tags,math,collections,json,hashlib
import itertools
# (prime block A, prime block B, seed A pin + two B targets, reverse seed)
SEEDS=[
 ([5],[13],((0,(1,0)),(0,(1,1)),(1,(0,2)),101),((0,(1,0)),(0,(1,-1)),(1,(0,2)),101)),
 ([5],[101],((0,(1,0)),(0,(-1,5)),(1,(3,-3)),11029),((0,(1,0)),(0,(-1,-5)),(1,(3,-3)),11029)),
 ([5,13],[17,29],((0,(1,0)),(0,(0,-24)),(2,(24,-4)),19647917),((0,(1,0)),(1,(-25,27)),(3,(35,3)),41808769)),
 ([5,13],[101,109],((0,(1,0)),(1,(17,47)),(2,(16,-46)),1766585957),((0,(1,0)),(0,(-51,39)),(1,(57,33)),3022480933)),
 ([5,13,17],[29,37,41],((0,(1,0)),(1,(-156,135)),(6,(-170,117)),2050746956506),((0,(1,0)),(0,(226,46)),(3,(221,-59)),2564793599317))]

def orbit(x,m,k):
    i,z=x;out=set()
    for t in [0,1]:
        j,w=(i,z) if t==0 else (m-1-i,conj(z))
        w=(k*w[0],k*w[1])
        for _ in range(4):out.add((j,w));w=(-w[1],w[0])
    return out

def run_case(pa,pb,forward,reverse,H,control):
    P,T=math.prod(pa),math.prod(pb);Q=P*T;aa,bb=tags(pa),tags(pb)
    a,b,c,L=forward;d,e,f,M=reverse
    # Move only the second target of each triple through an integer quarter-turn.
    # Whole orbit contains rotations, so a quarter-turn would be inert. Instead
    # use tagwise conjugation of the base vector before applying global dihedral closure.
    def alter(x):return (x[0],conj(x[1]))
    aa0=[a,e,f if not control else alter(f)];bb0=[d,b,c if not control else alter(c)]
    # Scales are primes above every seed radius, disjoint from all prime blocks.
    R0=max(norm(x[1]) for x in aa0+bb0);scales=[];k=math.isqrt(R0)+1
    while len(scales)<H:
        if all(k%d for d in range(2,math.isqrt(k)+1)) and math.gcd(k,Q)==1:scales.append(k)
        k+=1
    def build(xs,m):return sorted(set().union(*(orbit(x,m,k) for x in xs for k in scales)))
    A=build(aa0,len(aa));B=build(bb0,len(bb));assert len(A)==len(B)==24*H
    def point(a,rots,scale):
        i,x=a;u=mul(rots[i],x);return (scale*u[0],scale*u[1])
    XA=[point(a,aa,T) for a in A];XB=[point(b,bb,P) for b in B];assert len(set(XA))==len(A) and len(set(XB))==len(B) and not set(XA)&set(XB)
    R2A=max(norm(x[1]) for x in A);R2B=max(norm(x[1]) for x in B)
    C=collections.Counter();certs=0;crossrad=[0,0];fibers=[0,0];maxfiber=[0,0];minpin=[len(B),len(A)]
    def check_pin(pin,targets,coords,pinsP,tarP,tarPrimes,R2,side):
        nonlocal certs
        row=collections.defaultdict(list)
        for j,b in enumerate(targets):
            v=(pin[0]-coords[j][0],pin[1]-coords[j][1]);N=norm(v);assert N%Q==0
            label=N//Q;assert math.gcd(label,Q)==1
            row[label].append(j)
            if side==0:C[label]+=1
        minpin[side]=min(minpin[side],len(row));maxfiber[side]=max(maxfiber[side],max(map(len,row.values())))
        for ids in row.values():
            if len(ids)>1:fibers[side]+=1
            if len({norm(targets[j][1]) for j in ids})>1:crossrad[side]+=1
            m=len(ids)
            assert Q**(m*(m-1)//2) <= (4*R2)**(m*(m-1)//2)*tarP**(3*(m*m//4))
            for i,j in itertools.combinations(ids,2):
                t,u=targets[i][0],targets[j][0];D=math.prod(p for k,p in enumerate(tarPrimes) if (t^u)&(1<<(len(tarPrimes)-1-k)));S=tarP//D
                # Target numerator difference before common scale by the pin block.
                z=(coords[i][0]-coords[j][0],coords[i][1]-coords[j][1]);N=norm(z)//(pinsP*pinsP);assert norm(z)%(pinsP*pinsP)==0
                assert N%(pinsP*S**3)==0 and 0<N<=4*R2*tarP**2
                assert Q<=4*R2*D**3;certs+=1
    for pin in XA:check_pin(pin,B,XB,P,T,pb,R2B,0)
    for pin in XB:check_pin(pin,A,XA,T,P,pa,R2A,1)
    # Verify actual selected labels in both directions, including scale factors.
    if not control:
        for k in scales:
            for p0,p1,p2,target in [((a,aa,T),(b,bb,P),(c,bb,P),L),((d,bb,P),(e,aa,T),(f,aa,T),M)]:
                x=point(p0[0],p0[1],p0[2]);y=point(p1[0],p1[1],p1[2]);z=point(p2[0],p2[1],p2[2]);assert norm((x[0]-y[0],x[1]-y[1]))==norm((x[0]-z[0],x[1]-z[1]))==Q*target
                assert norm((k*(x[0]-y[0]),k*(x[1]-y[1])))==Q*target*k*k
    return dict(n=len(A),K=len(C),crossRadius=crossrad,nontrivialFibers=fibers,minPin=minpin,maxFiber=maxfiber,certs=certs,scales=scales,gcd=math.gcd(*C),digest=hashlib.sha256(','.join(map(str,sorted(C))).encode()).hexdigest())

def run():
    out=[]
    for pa,pb,f,r in SEEDS:
        for H in [1,2,4,8]:
            vals=[run_case(pa,pb,f,r,H,c) for c in [False,True]];out.append(dict(pa=pa,pb=pb,H=H,variants=vals));print(pa,pb,H,[(v['K'],v['crossRadius'],v['certs']) for v in vals],flush=True)
    return out
if __name__=='__main__':
    out=run();open('transport-results.json','w').write(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
