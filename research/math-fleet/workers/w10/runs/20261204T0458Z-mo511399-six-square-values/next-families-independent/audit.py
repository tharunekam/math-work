"""Replay local squareclasses, finite receipt counts, and the 38 new group labels."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from math import comb,gcd,isqrt,prod
from pathlib import Path
from unittest.mock import patch
from hashlib import sha256
import gzip,json,sys,importlib.util
D=Path(__file__).resolve().parent;BASE=D.parent
FAM=BASE/'four-family-jumps';J=BASE/'jurasic-2026'
sys.path.insert(0,str(BASE/'pell-projection-independent'))
import audit as audited
if Path(audited.__file__).resolve()==Path(__file__).resolve():raise RuntimeError('wrong independent replay dependency')
def digest(p):return sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(gzip.decompress(p.read_bytes())if p.suffix=='.gz'else p.read_bytes())
def verify_manifest(p,expect=None):
    if expect:assert digest(p)==expect
    for l in p.read_text().splitlines():
        h,name=l.split(maxsplit=1);assert digest(p.parent/name)==h
    return digest(p)
def curve(f,k):
    k2=k*k
    if f=='sadowski4':
        b=k2+2;c=(k2+1)*((k**3+2*k)**2-(k2+1)**2)
        t1=k2-k;t2=k2+k
        xs=[k2+1,t1*(t1+2),t2*(t2+2),(k**3+k)**2-2]
    else:
        assert f=='andrasek4'
        b=(k2-1)**2-k2;c=k**6-7*k**4+13*k2-3
        mid=k2*k2-3*k2-1;dx=2*k*(k2-3);xs=[k2-5,k2-1,mid-dx,mid+dx]
    return b,c,xs
def prior_models():
    p=BASE/'elliptic-search';s=BASE/'pell-specializations';out={}
    def add(key,f):out.setdefault(tuple(key),f)
    for name in ['published-five-inputs.tsv','inverse105-input.tsv']:
        for l in (p/name).read_text().splitlines():add(list(map(int,l.split()[:3])),name)
    for f,key,field in [(BASE/'generalized-four-CF/all-results.json.gz',None,'abc'),(s/'first16-summary.json','cases','abc'),(p/'767-bounded-crosscheck.json.gz','rows','coefficients')]:
        o=read(f);rows=o[key]if key else o
        for r in rows:add(r[field],str(f.relative_to(BASE)))
    paths=[p/n for n in ['fresh-four-refinements-cf100.json','fresh-rank4-cf80.json']]
    for group in ['new-highrank-cf80','new-complement-cf60','hybrid-new-receipts']:paths.extend(sorted((p/group).glob('*.json')))
    for f in paths:
        obj=read(f)
        for r in obj if isinstance(obj,list) else [obj]:
            abc=r.get('triple',r.get('abc'))
            if abc and (r.get('bounded_x') or r.get('status')=='exhausted_to_bound' or r.get('blocked')==0):add(abc,str(f.relative_to(BASE)))
    return out
def support(r):
    b,c,k=r['b'],r['c'],r['parameter'];assert 1<b<c
    if r['family']=='sadowski4':
        extra=[k**3+k-1,k**3+k+1,k**4+k*k-1,k**4+3*k*k+3]
    else:extra=[k-2,k+2,k*k-k-1,k*k+k-1,k**3-4*k-2,k**3-4*k+2]
    numbers={'b':b,'L':b-1,**{f'factor{i}':z for i,z in enumerate(extra)}}
    fac=r['fully_factored'];assert fac.keys()==numbers.keys()
    ps=set()
    for name,fs in fac.items():
        assert all(int(p)>1 and type(e)==int and e>=1 and audited.prime(int(p)) for p,e in fs.items())
        assert prod(int(p)**e for p,e in fs.items())==numbers[name];ps.update(map(int,fs))
    for dif in (b-1,c-1,c-b):
        for p in ps:
            while dif%p==0:dif//=p
        assert dif==1
    assert all(c%p==0 and audited.prime(p) for p in r['certified_c_divisors'])
    certs=r['large_prime_certificates']
    assert {int(p)for p in certs}=={p for p in ps|set(r['certified_c_divisors'])if p>=2**64}
    for p,obj in certs.items():assert int(p)==obj['n'];audited.check_recorded_prime(obj)
    expected={2,*ps,*r['certified_c_divisors']}
    assert sorted(p['p']for p in r['local_certificates'])==sorted(expected)
    return sorted(ps)
def local_value(v,p):
    v=F(v);a,b=v.numerator,v.denominator;e=0
    while not a%p:a//=p;e+=1
    while not b%p:b//=p;e-=1
    if p==2:return (e&1)+2*{1:0,3:1,5:2,7:3}[(a*pow(b,-1,8))%8]
    return (e&1)+2*(pow(a*pow(b,-1,p),(p-1)//2,p)!=1)
def place_data(r):
    b,c=r['b'],r['c'];es=[-b,-c,-b*c]
    for loc in r['local_certificates']:
        p=loc['p'];bits=3 if p==2 else 2
        for pt in loc['points']:
            x=F(pt['x']);ts=[x-t for t in es]
            if 0 in ts:
                j=ts.index(0);ts[j]=prod(y for y in ts if y)
            vec=[local_value(y,p) for y in ts]
            assert vec==pt['local_classes'] and pt['vector']==(vec[0]|(vec[1]<<bits))
def known_x(r,rec):
    b,c,xs=curve(r['family'],r['parameter'])
    assert (b,c,xs)==(r['b'],r['c'],r['seed_xs']) and (rec['abc'],rec['index'],rec['t'],rec['s'])==([1,b,c],r['index'],None,None)
    assert len(xs)==len(set(xs))==4 and min(xs)>0 and sorted(xs)==rec['all_x'] and not rec['new']
    assert rec['family']==r['family'] and rec['parameter']==r['parameter'] and int(rec['upper_bound'])==10**120
def priority(r,loc):
    b,c=r['b'],r['c'];ps=support(r);place_data(r)
    def mask(x):
        val=1<<len(ps) if x<0 else 0;x=abs(x);assert x
        for i,p in enumerate(ps):
            while x%p==0:x//=p;val^=1<<i
        assert isqrt(x)**2==x
        return val
    original=[b,(c-b)*b*(c-1),b-c,b-b*c,*[b*(c*x+1)for x in r['seed_xs']]]
    assert original==r['known_first_coordinate_basis']
    known=audited.lift_group(map(mask,original))
    keep=[k for k in r['squareclasses']if all(audited.local_ok(b%m,c%m,k%m,m)for m in audited.mods)]
    outside=[k for k in keep if mask(k)not in known]
    all_width=len(audited.lift_group([*known,*map(mask,keep)])).bit_length()-len(known).bit_length()
    assert outside==r['outside_classes'] and r['unwitnessed_dimension']==all_width
    return all_width
def four():
    pins={'pilot':verify_manifest(FAM/'SHA256SUMS','3479357ac3dfe63500f57f0ecac1e702a13de8fddfea9c40b429d2c75065071e'),'baseline_arithmetic':verify_manifest(BASE/'pell-projection-independent/SHA256SUMS','46d8aaf11365ed973d8cb766374c2a0b7c89fba7cc58ecadcec538aa74d31807'),'generalized_replay':verify_manifest(BASE/'generalized-projection-independent/SHA256SUMS')}
    R=read(FAM/'ranking.json');todo=read(FAM/'candidates.json.gz');receipts=read(FAM/'receipts.json.gz');summary=read(FAM/'summary.json')
    prior=prior_models();roster={};ids={};exclude={}
    for family,lo in [('sadowski4',2),('andrasek4',3)]:
        for k in range(lo,101):
            b,c,xs=curve(family,k);key=(family,k);abc=(1,b,c);ids[key]=len(ids)+1;roster[key]=abc
            if abc in prior:exclude[key]=prior[abc]
    assert len(set(roster.values()))==len(roster)==197 and len(exclude)==83
    assert {(f,k):(1,b,c)for f,k,b,c in R['excluded']}=={key:roster[key]for key in exclude}
    assert {(r['family'],r['parameter']) for r in todo}==set(roster)-set(exclude) and len(todo)==114
    recs={r['index']:r for r in receipts};assert len(recs)==len(receipts)==114 and not R['factor_gaps']
    got=Counter();hist=Counter();known_control_hits=0
    with patch.object(audited,'permitted_places',support),patch.object(audited,'verify_bound_and_controls',known_x):
        for r in todo:
            key=(r['family'],r['parameter']);assert r['index']==ids[key] and r['status']=='projected'
            rec=recs[r['index']];loc=audited.project(r);cf=audited.audit_cf(r,rec);score=priority(r,loc)
            assert rec['unwitnessed_dimension']==score and rec['convergent_streams']==r['estimated_streams']==cf['independent_stream_count']
            assert rec['convergent_terms']==sum(item[2]for item in rec['classes']) and rec['pell_solutions']==sum(item[3]for item in rec['classes'])
            assert rec['raw_k_count']==loc['raw'] and rec['after_projection']==loc['possible']
            b,c=r['b'],r['c'];sub=[x for x in range(1,5001)if isqrt(z:=(x+1)*(b*x+1)*(c*x+1))**2==z]
            assert sub==[x for x in rec['all_x']if x<=5000];known_control_hits+=len(sub)
            hist[score]+=1;got.update({k:rec[k]for k in ('raw_k_count','after_projection','after_local','convergent_streams','convergent_terms','pell_solutions')})
            got.update(local_places=loc['places'],local_point_witnesses=loc['local_point_witnesses'],positive_square_roots=cf['witnesses'])
    expected=sorted(todo,key=lambda r:(-r['unwitnessed_dimension'],-len(r['outside_classes']),r['estimated_streams']))
    assert [r['index']for r in R['ranking']]==[r['index']for r in expected]==[r['index']for r in receipts]
    assert {str(k):v for k,v in hist.items()}==R['hist'] and R['all_cost']==got['convergent_streams']
    assert dict((k,got[k])for k in summary['totals'])==summary['totals'] and summary['completed']==114 and summary['priority']==114-hist[0]==55
    return {'pins':pins,'source_models':len(roster),'previously_covered':len(exclude),'verified_disjoint_models':len(todo),'priority_histogram':dict(hist),'totals':dict(got),'primality_proof_nodes':audited.prime.cache_info().currsize,'naive_per_curve_small_control_x':[1,5000],'naive_total_examined':114*5000,'naive_positive_examined':known_control_hits,'original_bound':str(10**120),'qualification':'All four recorded positive values per curve and their exact roots, all local Kummer images and per-class stream counts were replayed. CF term and Pell-solution counts are sums of the archived run. Projection is a necessary filter and ordering statistic, with no Mordell–Weil rank implication.'}
def jurasic():
    indep=BASE/'jurasic-independent';pin=verify_manifest(indep/'SHA256SUMS')
    spec=importlib.util.spec_from_file_location('jurasic_replay',indep/'replay.py');old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
    earlier=read(indep/'replay.json');six={tuple(x['parameters'])for x in earlier['models']};all44=set(map(tuple,earlier['primitive_extended_parameters']))
    new={};count=0;witnesses=0
    for p in sorted((J/'primitive-results').glob('*.json')):
        row=read(p);key=tuple(row['parameters']);assert key not in new;new[key]=digest(p);r,a,b,n,sg=key;D0=r*r-1
        assert D0==a*b
        U=sum(comb(n,2*i)*r**(n-2*i)*D0**i for i in range(n//2+1));V=sum(comb(n,2*i+1)*r**(n-2*i-1)*D0**i for i in range((n-1)//2+1))
        assert U*U-D0*V*V==1
        c=(a+b)*V*V+2*sg*U*V;g=gcd(a,b,c);abc=(a,b,c);norm=tuple(v//g for v in abc)
        assert row['original_triple']==list(abc) and norm==tuple(row['triple']) and g==row['scale']==gcd(a,b,2*n) and gcd(*norm)==1 and c>a+b
        assert (g*((a+b)*(n*n-1)+sg*2*r*n))%D0==0 and g*(c-a-b)%D0==0
        s,t=abs(U+sg*a*V),abs(U+sg*b*V);assert s*s==a*c+1 and t*t==b*c+1
        base=a+b+c+2*a*b*c;tv=r*s*t
        sourced={g*(base-2*tv),g*(c-a-b)//D0,g*(base+2*tv)}
        assert len(sourced)==3 and min(sourced)>0 and set(row['known'])==sourced==set(map(int,row['positive']))
        d=a*b*c;X=1+r*s+s*t+r*t;Y=(r+s)*(s+t)*(r+t)
        assert [X,Y]==list(map(int,row['half_Q'])) and list(map(int,row['double_Q']))==[1,tv]
        target=(F(1,d),F(tv,d));assert old.add((F(X,d),F(Y,d)),(F(X,d),F(Y,d)),abc)==target
        for x,meta in row['positive'].items():
            x=int(x);y=int(meta['y']);assert y>0 and y*y==prod(v*x+1 for v in norm)
            i,j,h=meta['coefficients'];assert i==1 and (j,h)in [(2,0),(-2,0),(0,1)]
            p0=(0,1);q0={2:target,-2:(target[0],-target[1]),0:None}[j]
            p0=old.add(p0,q0,abc)
            if h:p0=old.add(p0,(-F(1,c),0),abc)
            assert g*p0[0]==x and abs(p0[1])==y;witnesses+=1
        assert row['radius']==12 and row['distinct_x_checked']==627 and not row['new'];count+=1
    assert len(six)==6 and len(new)==38 and not set(new)&six and set(new)|six==all44 and len(all44)==44
    s=read(J/'primitive-summary.json');assert s['completed']and not s['missing_parameters']and s['newly_run']==38 and s['counts']=={'3':44}
    return {'historical_independent_manifest':pin,'source_sha256':{p.name:digest(p)for p in [J/'primitive_extension.py',J/'saturated_pilot.py',J/'primitive-summary.json']},'reused_prior_models':len(six),'new_independent_witness_label_checks':witnesses,'new_models_checked':count,'primitive_parameter_keys':len(all44),'new_half_doubling_identities':count,'radius':12,'reported_finite_abscissae_per_model':627,'new_source_row_sha256':{','.join(map(str,k)):v for k,v in new.items()},'qualification':'Three signed-coordinate witnesses and their group labels were reconstructed for each of the 38 newly run models. The per-model count of 627 distinct finite abscissas and the absence of further positives in each finite ball are recorded native-run results. The full group enumeration was not repeated.'}
if __name__=='__main__':
    x=four();y=jurasic();p=D/'receipt.json';p.write_text(json.dumps({'four_families':x,'jurasic':y,'six_found':False},indent=2,sort_keys=True)+'\n');print(x['totals'],y['new_independent_witness_label_checks'],digest(p))
