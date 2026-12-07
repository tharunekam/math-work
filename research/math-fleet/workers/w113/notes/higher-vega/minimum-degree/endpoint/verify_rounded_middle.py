"""Replay the complete rounded one-active middle result against its two original atlases."""
from fractions import Fraction as F
from hashlib import sha1, sha256
from pathlib import Path
import json
import subprocess
import sys

from verify_rounded_16site_duals import run as check_duals
from verify_rounded_selector_atlas import check_atlas


def git_blob(data):
    return sha1(f"blob {len(data)}\0".encode()+data).hexdigest()


def run(middle, templates):
    base=check_atlas(middle)
    from verify_one_active import check_domain,volume6
    p=middle/'one-active-uniform-gap.json'
    cert=json.loads(p.read_bytes())
    roots,vol=check_domain(cert)
    mixed_empty=[];gap=[];umax=[];chartvol=F(0);count=0
    for D,t in zip(cert['roots'],roots):
        splits={path:(a,b) for path,a,b in D['splits']};leaves=dict(D['leaves'])
        def visit(path,ss):
            nonlocal chartvol,count
            if path in splits:
                i,j=splits[path];m=tuple((x+y)/2 for x,y in zip(ss[i],ss[j]))
                a=ss.copy();b=ss.copy();a[i]=m;b[j]=m
                visit(path+'0',a);visit(path+'1',b);return
            if leaves[path]!='chart':return
            count+=1;chartvol+=volume6(ss)
            for T,u,v in ss:
                gap.extend([(T-u-v)/6,(2-T+v-2*(u+v))/6])
                umax.extend([u,v])
                assert 0 < v <= u and T <=1
            for T,u,v in ss:
                for S,p,q in ss:
                    mixed_empty.append((u*(2-S-q)+v*(2-S-p)+p*(2-T-v)+q*(2-T-u))/72)
        visit('',t)
    assert count==26 and min(gap)==F(1,768) and max(umax)<=F(1,2)
    assert max(mixed_empty)==F(31,2048)
    assert F(base['unconditional_domain_volume'])+chartvol/vol==1
    dual=check_duals(False)
    assert dual['distance_L1_per_degree_deficit']==452
    raw={}
    for filename,oid in [('verify_c6_four_domains.js','cadedda8c98c1022581d798d94a678ffa4b99170'),
                         ('c6-active-all-chart-policies.json','525860b5149f772f98306d9866ed932b756e3a27')]:
        bs=(templates/filename).read_bytes();assert git_blob(bs)==oid
        raw[filename]=sha256(bs).hexdigest()
    old=subprocess.run(['node','verify_c6_four_domains.js'],cwd=templates,check=True,capture_output=True)
    output=old.stdout.decode()
    assert '3303' in output and '33030' in output
    ratio=500000
    b=F(23,6*ratio)
    assert 7*b<min(gap) and F(31,2048)+F(7,4*ratio)<F(1,50)
    tol=F(452,4)*F(23,6)+F(7,4)
    assert F(17,900)+tol/ratio<F(1,50)
    assert F(2,75)*1512>F(17,3)
    return {'complete_middle_polytope_tetrahedra':count+base['unconditional_tetrahedra'],
        'relative_domain_volume':str(F(base['unconditional_domain_volume'])+chartvol/vol),
        'sufficient_n_over_r':ratio,'other_238_sufficient_n_over_r':base['all_included_sufficient_n_over_r'],
        'central_box_sufficient_n_over_r_without_singleton_guard':1512,
        'strict_chart_guard_minimum':str(min(gap)),'chart_passive_scaled_maximum':str(max(umax)),
        'empty_Q_original_chart_energy':str(max(mixed_empty)),'occupied_Q_baseline_energy':'17/900',
        'occupied_Q_transport_coefficient':str(tol),'chart_tetrahedra':count,'source_hashes':raw,
        'original_16_site_verifier_output':output.strip(),'rounded_16_site_duals':dual}

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    middle=Path(sys.argv[1]) if len(sys.argv)>1 else here/'one-active-certificate'
    templates=Path(sys.argv[2]) if len(sys.argv)>2 else here.parent
    print(json.dumps(run(middle,templates),indent=2,sort_keys=True))
