import math, json, hashlib
W=360360
N=100_000
# Independent arithmetic replay using a divisor-count sieve on odd parts.
tau=[0]*(N+1)
for d in range(1,N+1):
    for m in range(d,N+1,d): tau[m]+=1

def v2(x): return (x & -x).bit_length()-1

def tau_d(j): return (1+v2(j+8))*tau[j>>v2(j)]
assert all(2*tau_d(j)<=j+2 for j in range(1,N+1))
assert all(2*tau_d(j)<=j+1 for j in range(9,N+1))
ties=[j for j in range(1,N+1) if 2*tau_d(j)==j+2]
assert ties==[2,4,6,8]
# Force actual failure at j=24 in a CRT class with a prime p and composite q.
L=math.lcm(W,64,17); A=L//64; ell=19
# Solve 16p+8=0 mod A, p=-1 mod 4, p=1 mod 19.
r=(-pow(2,-1,A))%A
r+=A*((-1-r)*pow(A,-1,4)%4)
M=4*A
r+=M*((1-r)*pow(M,-1,ell)%ell)
M*=ell
assert math.gcd(r,M)==1

def trial_prime(x):
    return x>=2 and all(x%d for d in range(2,math.isqrt(x)+1))

def factors(x):
    out=[]; d=2
    while d*d<=x:
        if x%d==0:
            e=0
            while x%d==0:x//=d;e+=1
            out.append((d,e))
        d+=1
    if x>1:out.append((x,1))
    return out

def td(x):return math.prod(e+1 for _,e in factors(x))

p=next(r+k*M for k in range(1000) if r+k*M>6*ell+1 and trial_prime(r+k*M))
n=16*p+8;q=(p-1)//6
assert n%A==0 and n%64==56 and p%ell==1
assert n%W==0 and math.gcd(q,96)==1 and q%ell==0 and q>ell
assert td(n-8)==10 and td(n-24)>26
cut=2*td(L)-2
assert all(2*td(math.gcd(n-j,L))<=j+2 for j in range(1,cut+1))
assert all(2*td(math.gcd(n-j,L))<=j+1 for j in range(9,cut+1))
assert all(trial_prime(x) for x,e in factors(n-24))
# Check the small numerical bounds used in the universal forced-prime proof.
margins={d:td(d) for d in [16,32,96,192,288]}
assert margins=={16:5,32:6,96:12,192:14,288:18}
assert 288**2+24==82968
# Verify exact local valuations and primitive form residues for a concrete J.
J=128;B=max(6,1+max(v2(j+8) for j in range(1,J+1)))
primes=[p for p in range(3,J+1,2) if trial_prime(p)]
odd=math.prod(p**(1+max((next(e for e in range(30) if j%p**(e+1)!=0)) for j in range(1,J+1))) for p in primes)
LJ=2**B*odd
N0=odd*((-8*pow(odd,-1,2**B))%(2**B))
for j in range(1,J+1):
    dj=(2**v2(j+8))*(j>>v2(j)); assert (N0-j)%dj==0 and LJ%dj==0
    assert math.gcd((N0-j)//dj,LJ//dj)==1
out={'checked_j':N,'ties':ties,'margins':margins,'threshold':82968,'example':{'L':L,'A':A,'ell':ell,'p_residue':r,'p_modulus':M,'p':p,'n':n,'q':q,'factor_n_minus_24':factors(n-24),'tau_n_minus_8':td(n-8),'tau_n_minus_24':td(n-24),'paired_shift_cutoff':cut},'finite_tuple_valuation_check':{'J':J,'B':B,'forms':J,'modulus_decimal_digits':len(str(LJ))},'status':'PASS'}
print(json.dumps(out,sort_keys=True))
