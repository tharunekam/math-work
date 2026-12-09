import json,sys,math,itertools
base=json.load(open(sys.argv[1])); cert=json.load(open(sys.argv[2]))
C=76388; J=504
primes=[p for p in range(2,1010) if all(p%d for d in range(2,math.isqrt(p)+1))]
def val(z,p):
    assert z!=0
    a=0
    while z%p==0: a+=1; z//=p
    return a
D=2**9*3**2*7*17**2*113
for p,e in [(2,9),(3,2),(7,1),(17,2),(113,1)]:
    l,L,x=next(r for r in base if r[0]==p)
    assert L%p**e==0 and (C*x*x-452)%p**e==0
T=math.isqrt((D*D+452)//C)+1
assert C*T*T-452>D*D and C*(T-1)**2-452<=D*D
rows=[]
for a,b,c,d in itertools.product(range(6,42),range(2,18),range(1,12),range(1,12)):
    h=(a+1)*(b+1)*(c+1)*(d+1)
    if h<=506: rows.append((a,b,c,d,h,2**a*3**b*7**c*113**d))
M=max(row[-1] for row in rows)
out={'old_D':str(D),'old_tau':360,'old_p_threshold':T,'core_rows':len(rows),'max_core':str(M),'max_row':list(next(row[:5] for row in rows if row[-1]==M)),'p_threshold':str((M+1)//13+1),'profiles':[list(row[:5])+[506//row[4]] for row in rows if 4*row[4]<=506],'branches':[]}
assert out['profiles']==[[6,2,1,1,84,6],[6,2,1,2,126,4],[6,2,2,1,126,4],[6,3,1,1,112,4],[7,2,1,1,96,5],[8,2,1,1,108,4],[9,2,1,1,120,4]]
for branch in (13,15):
    rows={r[0]:r for r in base}
    for r in cert['lift']+cert['branch'+str(branch)]+[[p,p*p,x] for p,x in cert['extra']]: rows[r[0]]=r
    assert sorted(rows)==primes
    for p,L,x in rows.values():
        assert x%p and L>J and p**val(L,p)==L
    for p in (2,3,5,7,11,13,17):
        _,L,x=rows[p]
        if p==2: assert (C*x*x+52)%64==56
        elif p==17: assert (C*x*x+52)%17==branch
        else: assert (C*x*x+52)%(p**(2 if p==3 else 1))==0
    minima=[]
    for j in range(1,J+1):
        if j==52: continue
        f=4 if j in (165,504) else 2
        v=[]
        for p,L,x in rows.values():
            z=C*x*x+52-j
            assert z%L
            v.append(val(z,p))
        tau=math.prod(e+1 for e in v)
        minimum=f*tau; budget=j+2-(j>52)
        assert minimum<=budget,(branch,j,minimum,budget)
        minima.append((j,minimum,budget))
    out['branches'].append({'residue':branch,'primes':len(primes),'checks':len(primes)*len(minima),'j504':next(m for j,m,b in minima if j==504),'min_earlier_slack':min(b-m for j,m,b in minima if j>52),'ties':[j for j,m,b in minima if m==j+2]})
print(json.dumps(out,separators=(',',':')))
