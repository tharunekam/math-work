"""Independent all-branch comparison and exact controls for the finite transport report."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,lcm,prod,isqrt
from itertools import combinations
import gzip,hashlib,json
from transport import classify
D=Path(__file__).resolve().parent

def plot(case):
    report=json.loads((D/f'case-{case}.json').read_text())
    roots=list(map(F,report['target']))
    raw=gzip.decompress((D/f'case-{case}-marks.tsv.gz').read_bytes()).decode().splitlines()
    marks={}
    for line in raw:
        n,d,f=map(int,line.split());p=F(n,d);v=prod(p-r for r in roots)
        assert v>=0 and isqrt(v.numerator)**2==v.numerator and isqrt(v.denominator)**2==v.denominator
        assert p not in marks and f in (0,1);marks[p]=bool(f)
    assert len(marks)==report['final_pool']
    counts=[]
    for pole in [None,*roots]:
        if pole is None:
            rr,mm=roots,marks
        else:
            rr=[F(0),*[1/(r-pole) for r in roots if r!=pole]]
            mm={1/(p-pole):f for p,f in marks.items() if p!=pole}
            mm[F(0)]=False
        for sign in [1,-1]:
            rr0=[sign*r for r in rr];lo=min(rr0);hi=max(rr0)
            good=[sign*p-lo for p in mm if sign*p>hi];pairs=0
            for a,b in combinations(good,2):
                # Clear the two rational denominators before computing the integer gcd.
                den=lcm(a.denominator,b.denominator)
                gg=F(gcd(int(a*den),int(b*den)),den)
                pairs+=gg>hi-lo
            assert pairs==0
            counts.append(dict(pole=str(pole),sign=sign,exterior=len(good),pairs=pairs))
    return counts

c=[1,5,26];xs=[1,4,24,97,17480760];rs=[F(-1,k) for k in c]
assert all(isqrt(prod(1+k*x for k in c))**2==prod(1+k*x for k in c) for x in xs)
for fresh,expected in [({F(97)},True),(set(),False)]:
    ans=classify(set(map(F,xs)),rs,fresh,5)
    assert any(m['abc']==tuple(c) and m['xs']==xs for chart in ans for m in chart['models'])==expected
second_rs=[0,529,5929];a0=1-529;a1=1-5929
a4=3-2*(529+5929)+529*5929;a6=a0*a1
local=[2,3-529-5929-1,0,a4,a6]
delta=16*prod((b-a)**2 for a,b in combinations(second_rs,2))
v2=lambda x:(x&-x).bit_length()-1
assert list(map(v2,[delta,local[1],local[3],local[4]]))==[10,3,3,7]
assert local[1]//2%2==local[3]//4%2==local[4]//8%2==local[4]//16%2==0
assert 26565*2**(v2(delta)-7)==212520
hist=json.loads((D.parent/'independent-route/cremona-bins/intpts.210000-219999-pair4.json').read_text())
src=[-2530,-759,-30];oldroots=[4*z+4424 for z in src]
assert any(row['source']=='212520d2' and row['roots4']==oldroots for row in hist['example_cliques'])
receipt={'known_five':{'abc':c,'xs':xs,'one_designated_fresh':True,'no_designated_fresh_has_no_output':True},
         'second_target_tate_at_2':{'translated_ainvs':local,'v2_discriminant':v2(delta),'kodaira':'III*','conductor_exponent':3,'global_conductor':212520},
         'cached_source_class':{'source':'212520d2','roots4':oldroots,'source_file':'independent-route/cremona-bins/intpts.210000-219999-pair4.json'},
         'all_branches_brute_gcd':{str(i):plot(i) for i in [1,2]}}
(D/'controls.json').write_text(json.dumps(receipt,indent=2)+'\n')
