"""Even-half-degree search in the quadratic nonsplit model, using fixed slope resultants."""
import argparse,csv,json,random,sys
from pathlib import Path
root=Path(__file__).resolve().parent.parent
# Support the published sibling directories and the original workspace checkout.
slope_dir = next(root / name for name in ('slope-five', 'resume-family') if (root / name / 'slope5.py').is_file())
fixed_dir = next(root / name for name in ('fixed-slopes', 'resume-general') if (root / name / 'resultants.jsonl').is_file())
sys.path.insert(0,str(slope_dir))
from slope5 import Field

class EvenField(Field):
    def __init__(self,p):
        super().__init__(p)
        self.piv={}
        for i in range(p):
            a=1<<i;z=self.sq(a)^a
            while z and z.bit_length() in self.piv:
                u,v=self.piv[z.bit_length()];z^=u;a^=v
            if z:self.piv[z.bit_length()]=z,a
        self.eta=next(1<<i for i in range(p) if self.solve(1<<i) is None)
    def solve(self,z):
        a=0
        while z:
            v=self.piv.get(z.bit_length())
            if v is None:return None
            z^=v[0];a^=v[1]
        return a
    def extmul(self,x,y):
        a,b=x%self.q,x//self.q
        c,d=y%self.q,y//self.q
        ac=self.mul(a,c);bd=self.mul(b,d)
        return ac^self.mul(self.eta,bd)^((self.mul(a^b,c^d)^ac)<<self.p)

def powers(K,x,n):
    a=[1]
    for _ in range(n):a.append(K.mul(a[-1],x))
    return a
def binom(n):
    i=n
    while True:
        yield i
        if not i:break
        i=(i-1)&n

def branch(K,t,r,a):
    t2=K.sq(t);P=t^t2
    H=[0,2]
    for j in range(2,a+2):H.append((H[-1]^H[-2])<<1)
    tt=powers(K,t,a)
    # Polynomial expansions in the indeterminate X where z=X+P omega.
    pw=[1]
    for j in range(a+1):pw.append(K.extmul(pw[-1],P*K.q))
    real=[0]*(a+2);imag=[0]*(a+2)
    def add(l,c):
        for i in binom(l):
            val=K.extmul(c,pw[l-i]);real[i]^=val%K.q;imag[i]^=val//K.q
    add(a+1,r^K.q)
    for i in binom(a):
        for j in range(i+2):
            if H[i+1]>>j&1:add(a+1-j,tt[i])
    found=[]
    for X in K.roots(K.gcd(K.trim(real),K.trim(imag))):
        A=K.solve(X^K.mul(K.eta,t2))
        if A is not None:
            x=((t*K.q)|A)&~1
            assert K.extpow(x,a*K.q-a-1)^K.extpow(x^1,a*K.q-a-1)==(K.q^r)
            found.append(x)
    return found

def search(a,p,data,trials):
    K=EvenField(p);pairs={int(k):v for k,v in data['nonzero_powers_of_b_squared_plus_b_by_t_degree'].items()};n=data['degree_in_t']
    upper=max(max(ls) for ls in pairs.values())
    rng=random.Random(785110+a*1024+p)
    for i in range(trials):
        r=rng.randrange(K.q);nu=K.sq(r)^r^K.eta; np=powers(K,nu,upper)
        f=[0]*(n+1)
        for l,s in pairs.items():
            for e in s:f[l]^=np[e]
        xs=[]
        for t in K.roots(f):
            if t in (0,1):continue
            x=branch(K,t,r,a)
            if x:xs.append(x[0])
            if len(xs)==3:return [a,p,K.poly,K.eta,r+K.q,*sorted(xs),i+1]
    return None

def small(a,p):
    K=EvenField(p);d=a*K.q-a-1;bins={}
    for x in range(0,K.q*K.q,2):
        b=K.extpow(x,d)^K.extpow(x^1,d)
        xs=bins.setdefault(b,[]);xs.append(x)
        if len(xs)==3:return [a,p,K.poly,K.eta,b,*xs,-1]
    return None

if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('a',type=int);pa.add_argument('p',nargs='+',type=int);pa.add_argument('--trials',type=int,default=600)
    args=pa.parse_args()
    d=next(x for x in map(json.loads,(fixed_dir/'resultants.jsonl').open()) if x['a']==args.a)
    w=csv.writer(sys.stdout,lineterminator='\n');w.writerow(['a','p','poly','eta','output','x0','x1','x2','trials']);sys.stdout.flush()
    for p in args.p:
        s=small(args.a,p) if p<=8 else search(args.a,p,d,args.trials)
        if s:w.writerow(s);sys.stdout.flush()
        else:print(f'no certificate a={args.a} m={p}',file=sys.stderr,flush=True)
