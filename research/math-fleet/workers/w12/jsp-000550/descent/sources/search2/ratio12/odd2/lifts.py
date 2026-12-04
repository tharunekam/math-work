"""Lift both frozen coefficient witnesses to all new bad-place and all old good-place coordinates."""
import itertools,json,math,sys
from pathlib import Path
from export import data,projected
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'../../../c/ratio12'))
from joint import index
from verify_mixed import tagged
N=6048

def good_data():
    result={}
    for file in ('mixed1008.txt','good8.txt'):
        for p,_,_,_,order,rel,_,allowed in tagged(HERE/'../../../c/ratio12'/file,'GOOD '):
            if p in result:continue
            h=math.lcm(*(next(k for k in range(1,math.prod(order)+1) if index([k*(i==j) for i in range(6)],order,rel)==0) for j in range(6)))
            result[p]=(h,order,rel,set(allowed))
    return result

def crt(v,mods):
    m=math.prod(mods)
    return sum(a*(m//n)*pow(m//n,-1,n) for a,n in zip(v,mods,strict=True))%m

def lift(win,gd,bd):
    m=win['coefficients']
    options=[[w for w in d['cells_and_complete_coordinates'] if list(w[0]) in projected(d,m,N)] for d in bd.values()]
    for pair in itertools.product(*options):
        residues=[]
        mods=[2,3,7,25,11,23]
        for f in mods:
            all_good=[(o,r,a) for h,o,r,a in gd.values() if h//math.gcd(N,h)==f]
            newtests=[]
            for d,(cell,w) in zip(bd.values(),pair,strict=True):
                for j,n in enumerate(d['factor_orders']):
                    extra=n//math.gcd(n,N)
                    if extra>1 and f%extra==0:
                        newtests.append(([v[j] for v in d['generator_columns']],n,w[j]))
            space=(itertools.product(range(f),repeat=6) if f<=7 else
                   (v+(0,0,0,0) for v in itertools.product(range(f),repeat=2)))
            for u in space:
                vec=[x+N*y for x,y in zip(m,u,strict=True)]
                if all(sum(a*b for a,b in zip(vec,col,strict=True))%n==target for col,n,target in newtests) and all(index(vec,o,r) in a for o,r,a in all_good):
                    residues.append(u);break
            else:break
        if len(residues)!=len(mods):continue
        M=N*math.prod(mods)
        z=[x+N*crt(v,mods) for x,v in zip(m,zip(*residues,strict=True),strict=True)]
        good={}
        for p,(h,o,r,a) in gd.items():
            w=index(z,o,r);assert w in a and M%h==0;good[p]=w
        odd={}
        for (p,d),(c,v) in zip(bd.items(),pair,strict=True):
            a=[sum(x*col[j] for x,col in zip(z,d['generator_columns'],strict=True))%n for j,n in enumerate(d['factor_orders'])]
            assert a==v and all(M%n==0 for n in d['factor_orders']);odd[p]=[c,a]
        assert all((w-x)%N==0 for w,x in zip(z,m,strict=True))
        return dict(mask=win['mask'],coefficients=z,modulus=M,new_bad_places=odd,prior_good_exact=good)
    raise ValueError('No lift of the selected residues')

if __name__=='__main__':
    gd=good_data();bd=data()
    for l in (HERE/'../witness6048/witnesses.jsonl').read_text().splitlines():
        print(json.dumps(lift(json.loads(l),gd,bd),sort_keys=True))
