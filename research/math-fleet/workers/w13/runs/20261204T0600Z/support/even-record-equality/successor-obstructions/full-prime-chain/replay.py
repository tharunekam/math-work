import math,itertools,json,collections
J=(1,2,3,4,5,6,8,9,10,12,16,18,20,24)
P=(2,3,5,7,11,13)
L=720720
M=512*243*125*7*11*13

def factors(n):
    out={}; p=2
    while p*p<=n:
        while n%p==0: out[p]=out.get(p,0)+1; n//=p
        p+=1
    if n>1:out[n]=1
    return out

def val(n,p):
    assert n!=0
    a=0
    while n%p==0:a+=1;n//=p
    return a

def tau(n):return math.prod(a+1 for a in factors(n).values())
rows={};pure_max=0
for j in J:
    f=factors(j)
    exps=[range(e,j+2) if e==val(L,p) else [e] for p,e in f.items()]
    rr=[]
    for aa in itertools.product(*exps):
        D=math.prod(p**a for p,a in zip(f,aa));t=math.prod(a+1 for a in aa)
        if t<=j+2:pure_max=max(pure_max,D)
        if 2*t>j+2:continue
        b=(j+2)//t
        assert b in (2,3)
        cert=next((p for p in P if D%p and (-j*pow(D,-1,p))%p not in {x*x%p for x in range(p)}),0) if b==3 else 0
        assert b==2 or cert
        rr.append([D,t,b,cert])
    rows[j]=rr
assert pure_max==131072
allowed={j:{r[0] for r in rr} for j,rr in rows.items()}
# Direct enumerate all 21600 joint lifts, via CRT of 2/3/5 components.
counts=collections.Counter();ties=collections.Counter()
for a,b,c in itertools.product(range(0,512,16),range(0,243,9),range(0,125,5)):
    d=[]
    for j in J:
        core=math.prod(math.gcd(z-j,powp) for z,powp in [(a,512),(b,243),(c,125)] if j%next(p for p in (2,3,5) if powp%p==0)==0)*math.prod(p for p in (7,11,13) if j%p==0)
        d.append(core)
    if any(v not in allowed[j] for j,v in zip(J,d)):continue
    counts[tuple(d)]+=1
    ties[tuple(j for j,v in zip(J,d) if 2*tau(v)==j+2)]+=1
assert len(counts)==100 and sum(counts.values())==17050
# Construct one complete 24-form admissibility residue for each valuation profile.
# Choose 0 for inactive 3- and 5-adic branches, and set the other wheel primes' squares to divide n.
for ds in counts:
    D=dict(zip(J,ds));a=val(D[16],2); residues=[(16+2**a,2**(a+1))]
    if D[9]>9: h=val(D[9],3);residues.append((9+3**h,3**(h+1)))
    elif D[18]>18: h=val(D[18],3);residues.append((18+3**h,3**(h+1)))
    else:residues.append((0,27))
    elevated=[j for j in (5,10,20) if D[j]>j]
    residues.append((elevated[0]+25,125) if elevated else (0,25))
    residues += [(0,p*p) for p in (7,11,13,17,19,23)]
    mod=math.prod(m for _,m in residues)
    n=sum(a*(mod//m)*pow(mod//m,-1,m) for a,m in residues)%mod+mod
    for j in range(1,25):
        core=math.prod(p**val(n-j,p) for p in (2,3,5,7,11,13,17,19,23))
        assert (j not in D or core==D[j]) and 2*tau(core)<=j+2 and math.gcd((n-j)//core,mod)==1 and mod%core==0
out={'modulus':M,'pure_max':pure_max,'rows':rows,'profiles':len(counts),'all_lifts':21600,'passing_lifts':sum(counts.values()),'tie_counts':{','.join(map(str,k)):v for k,v in sorted(ties.items())},'admissible_24_profiles':len(counts)}
print(json.dumps(out,sort_keys=True,separators=(',',':')))
