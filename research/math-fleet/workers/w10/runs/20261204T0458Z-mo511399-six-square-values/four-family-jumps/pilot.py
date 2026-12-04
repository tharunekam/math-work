"""Rank candidate generic four-input models by locally admissible factor classes outside the known point span."""
from pathlib import Path
import gzip,json,sys
from math import prod,isqrt
here=Path(__file__).resolve().parent;base=here.parent;ps=base/'pell-specializations';el=base/'elliptic-search'
sys.path[:0]=[str(ps),str(base/'regular-family-search')]
from generate import curve
from projected import prepare_curve
from local_descent import insert
from fast_residue import mods,local,local_roots

def old_models():
    old=set()
    for n in ('published-five-inputs.tsv','inverse105-input.tsv'):
        old|={tuple(map(int,l.split()[:3]))for l in (el/n).read_text().splitlines()}
    gs=json.load(gzip.open(base/'generalized-four-CF'/'all-results.json.gz'))
    old|={tuple(r['abc'])for r in gs}
    old|={tuple(r['abc'])for r in json.loads((ps/'first16-summary.json').read_text())['cases']}
    old|={tuple(r['coefficients'])for r in json.load(gzip.open(el/'767-bounded-crosscheck.json.gz'))['rows']}
    paths=[el/'fresh-four-refinements-cf100.json',el/'fresh-rank4-cf80.json']
    for n in ('new-highrank-cf80','new-complement-cf60','hybrid-new-receipts'):paths.extend((el/n).glob('*.json'))
    for p in paths:
        val=json.loads(p.read_text())
        for r in (val if isinstance(val,list)else [val]):
            v=r.get('triple',r.get('abc'))
            if v and (r.get('bounded_x')or r.get('status')=='exhausted_to_bound'or r.get('blocked')==0):old.add(tuple(v))
    return old

def classify(r):
    b,c=r['b'],r['c'];roots=sorted(set(p for d in r['fully_factored'].values()for p in d));width=len(roots)
    def squaremask(n):
        v=(1<<width)if n<0 else 0;n=abs(n);assert n>0
        for i,p in enumerate(roots):
            while n%p==0:n//=p;v^=1<<i
        assert isqrt(n)**2==n
        return v
    # First Kummer coordinate is X+b. At X=−b use the limiting torsion product.
    gens=[b,(c-b)*b*(c-1),b-c,b-b*c]+[b*(c*x+1)for x in r['seed_xs']]
    known={}
    for n in gens:insert(known,squaremask(n))
    total=known.copy()
    def inside(v):
        while v:
            i=v.bit_length()-1
            if i not in known:return False
            v^=known[i]
        return True
    outside=[]
    for k in r['squareclasses']:
        if not all(local(1%m,b%m,c%m,k%m,m)for m in mods):continue
        v=squaremask(k);insert(total,v)
        if not inside(v):outside.append(k)
    r.update(unwitnessed_dimension=len(total)-len(known),outside_classes=outside,known_first_coordinate_basis=gens)
    F=r['fully_factored']['L'];cost=0
    for k in r['squareclasses']:
        if not all(local(1%m,b%m,c%m,k%m,m)for m in mods):continue
        D=b*k
        if isqrt(D)**2==D:continue
        cost+=prod(sum(len(row[2])for row in local_roots(D%(p**(2*e)),p,e))for p,e in F.items())
    r['estimated_streams']=cost

def main():
    old=old_models();rows=[];excluded=[];ordinal=0
    for family,lo in [('sadowski4',2),('andrasek4',3)]:
        for k in range(lo,101):
            ordinal+=1;b,c,xs=curve(family,k)
            if (1,b,c) in old:excluded.append((family,k,b,c));continue
            if family=='sadowski4': extra=[k**3+k-1,k**3+k+1,k**4+k*k-1,k**4+3*k*k+3]
            else:extra=[k-2,k+2,k*k-k-1,k*k+k-1,k**3-4*k-2,k**3-4*k+2]
            vals={'b':b,'L':b-1,**{f'factor{i}':z for i,z in enumerate(extra)}}
            r=prepare_curve(b,c,xs,vals,dict(family=family,parameter=k,index=ordinal,t=None,s=None,seed_xs=xs))
            if r['status']=='projected':classify(r)
            rows.append(r)
    (here/'candidates.json.gz').write_bytes(gzip.compress(json.dumps(rows,separators=(',',':')).encode(),compresslevel=9,mtime=0))
    from collections import Counter
    eligible=[r for r in rows if r['status']=='projected']
    ranking=sorted(eligible,key=lambda r:(-r['unwitnessed_dimension'],-len(r['outside_classes']),r['estimated_streams']))
    out=dict(k_max=100,excluded=excluded,factor_gaps=[r for r in rows if r['status']!='projected'],hist=dict(Counter(r['unwitnessed_dimension']for r in eligible)),all_cost=sum(r['estimated_streams']for r in eligible),ranking=[{n:r[n]for n in ('index','family','parameter','unwitnessed_dimension','estimated_streams','projected_k_dim')}|{'outside':len(r['outside_classes'])}for r in ranking])
    (here/'ranking.json').write_text(json.dumps(out,indent=2)+'\n')
    print('excluded',len(excluded),'gaps',len(out['factor_gaps']),'hist',out['hist'],'all cost',out['all_cost'],'top',out['ranking'][:7])
if __name__=='__main__':main()
