import json,itertools,math,hashlib,pathlib,sys
sys.set_int_max_str_digits(0)
def F(v):
 ds=[int(a) for a in '0'+str(v)+'0'];return int(''.join(str(abs(a-b)) for a,b in zip(ds,ds[1:])))
def D(v):
 ds=list(map(int,str(v)));return int('0'+''.join(str(abs(a-b)) for a,b in zip(ds,ds[1:])))
def T(v):return v*(v+1)//2
def block_sum(entries):
 s=sum((F(a//2)*x+F(a*a//2)*x*x) for a,x in entries);s+=sum(F(a*b)*x*y for (a,x),(b,y) in itertools.combinations(entries,2));return s-20*entries[-1][1]**2
# Direct decimal tests independent of count arithmetic, every list ending in coefficient 2.
k=0
for size in range(1,6):
 for p in itertools.product((2,4,8),repeat=size-1):
  A=(*p,2); e=[(a,10**(4*3**j)) for j,a in enumerate(A)];n=sum(a*x for a,x in e);m=T(n);d=D(m);assert 10*d==block_sum(e);assert str(d)[0]=='2' and len(str(m))==len(str(d))+1;k+=1
sample=[]
for M in range(1,2001):
 q=M
 while not q%2:q//=2
 while not q%5:q//=5
 counts={4:2,8:q-1,2:q};s=sum(t*(F(a//2)+F(a*a//2))+t*(t-1)//2*F(a*a) for a,t in counts.items())+sum(t*u*F(a*b) for (a,t),(b,u) in itertools.combinations(counts.items(),2))-20
 assert s%q==0 and sum(a*t for a,t in counts.items())%q==0
 if M in (1,3,12,375,1000,1999):sample.append([M,q,s])
# Write one actual n, m and D modulo 12 at the certified exponent choice, using exact integers throughout.
q=3;N=4;A=[4]*2+[8]*(q-1)+[2]*q;e=[(a,10**(N*3**j)) for j,a in enumerate(A)];n=sum(a*x for a,x in e);m=T(n);d=D(m);assert n%12==m%12==d%12==0 and 10*d==block_sum(e)
print(json.dumps(dict(scope='independent raw factorization and count replay, no whole root solution',exact_direct_lists=k,moduli=2000,sample_residues=sample,actual_12=dict(index_digits=len(str(n)),input_digits=len(str(m)),output_digits=len(str(d)),remainders=[n%12,m%12,d%12]),program_sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()),indent=2))
