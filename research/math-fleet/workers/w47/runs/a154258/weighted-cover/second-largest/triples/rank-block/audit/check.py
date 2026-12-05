"""Independent arithmetic, grouping, sample-stream and wildcard audit of the B500 proof."""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from math import gcd, lcm, prod
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0,str(ROOT.parent/'validation'))
import replay


def ordinary(data, D, periods, preserve=0):
    left = set(periods)
    slack = Fraction(1)
    records = []
    for step in data['steps']:
        group = set(step['removed'])
        assert group and group<=left and len(group)==len(step['removed'])
        left -= group
        H = lcm(6,*(periods[p] for p in left))
        if preserve:
            assert H%preserve==0
        costs = {p:replay.lift_cost(p,gcd(H,periods[p]),D%periods[p]) for p in group}
        assert costs=={int(p):Fraction(v) for p,v in step['costs'].items()}
        total = sum(costs.values(),Fraction(0))
        assert total<1 and total==Fraction(step['sum'])
        if preserve:
            for p,cost in costs.items():
                # A zero stride merges all three linear positions, so this is
                # the independently recomputed single-position obstruction.
                assert replay.lift_cost(p,gcd(H,periods[p]),0)<=cost
        slack=min(slack,1-total)
        records.append((sorted(group),H,total))
    assert sorted(left)==data['core']
    return records,slack


def strides(primary,conditional):
    periods = {p:len(replay.sequence(p)) for p in replay.primes(500) if p!=2}
    L = lcm(6,*periods.values())
    target=55440
    assert L==primary['lcm'] and primary['bound']==500
    blocks=primary['blocks']
    assert gcd(*(b['stride'] for b in blocks))==target==primary['gcd']
    assert len({b['ell'] for b in blocks})==len(blocks)==primary['stride_count']
    assert all(target%k==0 for k in (6,11,5040)) and target//5040==11 and gcd(11,5040)==1
    distinct = {}
    sums = []
    cases=[]
    groups=costs=0
    min_slack=Fraction(1)
    for b in blocks:
        D=b['stride'];ell=b['ell'];assert D%6==0 and L%D==0 and ell in replay.primes(ell)
        part=L//D
        assert part>1
        while part%ell==0:
            part//=ell
        assert part==1
        records,slack=ordinary(b['reduction'],D,periods)
        min_slack=min(min_slack,slack)
        groups+=len(records);costs+=sum(len(g) for g,h,t in records)
        core=tuple((p,D%periods[p]) for p in b['reduction']['core'])
        assert sorted(x['parity'] for x in b['parities'])==[0,1]
        representatives=[]
        for x in b['parities']:
            assert x['cover']==0 and x['primes']==len(core) and x['pairs']==16384
            k=core,x['parity'],x['pairs'],x['seed'],x['span']
            if k not in distinct:
                distinct[k]=(ell,x)
            assert x==distinct[k][1]
            representatives.append((distinct[k][0],x['parity']))
        cases.append({'ell':ell,'representatives':representatives})
    assert len(distinct)==primary['distinct_core_searches']
    assert conditional['rank_divides']==5040
    reduction=conditional['ordinary_reduction']
    records,slack=ordinary(reduction,conditional['certificate_stride'],periods,10080)
    core_lcm=lcm(6,*(periods[p] for p in reduction['core']))
    assert core_lcm==conditional['periods_core_lcm']==241920
    S,H,total=records[0]
    assert S==[43,89,197,199,263,307,331,373,419] and gcd(H,11)==1 and total==Fraction(67,121)
    assert total+Fraction(2,11)==Fraction(89,121)<1
    second=next(p for p in replay.primes(600) if p>500)
    first23=replay.primes(89)[1:]
    assert second==503 and len(first23)==23 and 2203 in replay.primes(2203)
    return ({'rank_constraint_gcd':target,'period_lcm':L,'stride_count':len(blocks),'base_primes':len(periods),
        'lift_groups_replayed':groups,'lift_fractions_replayed':costs,'least_stride_slack':str(min_slack),
        'parity_stride_obligations':2*len(blocks),'distinct_finite_searches_inherited':len(distinct),'strides':cases,
        'core_prime_count':len(reduction['core']),'conditional_core_lcm':core_lcm,'conditional_lift_groups':len(records),
        'conditional_costs':sum(len(g) for g,h,t in records),'conditional_least_slack':str(slack),
        'joint_group':S,'joint_fixed_index_modulus':H,'joint_modulus_mod_11':H%11,'ordinary_cost':str(total),
        'joint_cost':str(total+Fraction(2,11)),'joint_slack':str(1-total-Fraction(2,11)),
        'necessary_second_prime':second,'minimum_odd_radical_given_previous_bounds':prod(first23)*second*2203},H)


def words():
    mask=(1<<64)-1
    w=47
    while True:
        w=(w+0x9e3779b97f4a7c15)&mask
        a=((w^(w>>30))*0xbf58476d1ce4e5b9)&mask
        b=((a^(a>>27))*0x94d049bb133111eb)&mask
        yield b^(b>>31)


def block_rows(par):
    rng=words()
    rows=[]
    for j in range(256):
        start,t=2+next(rng)%100000000,2+next(rng)%100000000
        block=[]
        for s in range(start,start+504,2):
            odd=int(s%3!=0)+int(t%3!=0)
            if odd and odd%2!=par:
                block.append((j,s,t))
        assert all(a[1]<b[1] for a,b in zip(block,block[1:]))
        assert all((s-start)%2==0 and s-start<=502 and v==t for _,s,v in block)
        rows.extend(block)
    return rows


def source_tests(conditional):
    base=ROOT.parents[2]/'weighted-core.cpp'
    out={}
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        primelist=work/'primes';primelist.write_text('3\n5\n')
        for mode in ('blocks','short'):
            generated=work/f'{mode}.cpp'
            subprocess.run([sys.executable,str(ROOT/f'build_{mode}.py'),str(base),str(generated)],check=True)
            s=generated.read_text();anchor='    for(int q:primes){'
            assert s.count(anchor)==1
            block='block_id[i]' if mode=='blocks' else '0'
            emission='    for(unsigned i=0;i<pairs.size();++i) cout<<'+block+'<<" "<<pairs[i].first<<" "<<pairs[i].second<<char(10);\n    return 0;\n'
            # The search function remains unmodified. Only the input path is
            # instrumented to print the exact generated stream before search.
            generated.write_text(s.replace(anchor,emission+anchor))
            exe=work/f'test-{mode}'
            subprocess.run(['c++','-std=c++17','-O2',f'-DBLOCKS={int(mode=="blocks")}',f'-DGENERATED="{generated}"',str(HERE/'harness.cpp'),'-o',str(exe)],check=True)
            stats=json.loads(subprocess.check_output([str(exe)]))
            sample_receipt=[]
            for par in (0,1):
                expected=block_rows(par) if mode=='blocks' else [(0,s,t) for s,t in replay.samples(par,16384,47,100000000)]
                assert all(s>=2 and t>=2 and ((s%3!=0) or (t%3!=0)) and (int(s%3!=0)+int(t%3!=0))%2!=par for j,s,t in expected)
                cfg=conditional['searches'][par]['large_rank' if mode=='blocks' else 'short_rank']
                assert cfg['pairs']==len(expected) and cfg['parity']==par and cfg['primes']==30 and cfg['cover']==0
                raw=subprocess.check_output([str(exe),'256' if mode=='blocks' else '16384',str(par),'47',str(primelist),'100000000','36','504' if mode=='blocks' else str(cfg['wildcard'])])
                expected_bytes=''.join(f'{j} {s} {t}\n' for j,s,t in expected).encode()
                assert raw==expected_bytes
                sample_receipt.append({'parity':par,'count':len(expected),'sha256':sha256(raw).hexdigest()})
            out[mode]={'adversarial_trials':stats,'streams':sample_receipt}
    return out


def occupancies(conditional):
    catalogs={g:json.loads((ROOT/('candidates.json' if g==5040 else 'g55440/candidates.json')).read_text()) for g in (5040,55440)}
    maxima={}
    per_prime={}
    for par in (0,1):
        sample=replay.samples(par,16384,47,100000000)
        for g,cat in catalogs.items():
            values={}
            for r in cat['candidates']:
                q,T=r['prime'],r['period']
                k=(q,par)
                if k not in per_prime:
                    f=replay.sequence(q)
                    assert len(f)==T
                    counts=Counter((f[s%T]+f[t%T]**2)%q for s,t in sample)
                    per_prime[k]=max(counts.values())
                values[q]=per_prime[k]
            cap=max(values.values())
            if g==5040:
                cfg=conditional['short_rank_capacities'][par]
                assert cfg['parity']==par and dict(cfg['prime_peaks'])==values and cfg['max']==cap
                assert conditional['searches'][par]['short_rank']['wildcard']==cap
            maxima[f'{g}-parity-{par}']={'maximum':cap,'primes_at_maximum':[q for q,v in values.items() if v==cap]}
    return maxima


def cassini(H):
    sample_primes=[2311,3169,3361,3851,4159,9241,11087,18481,21121,24023,28643,45361]
    small=json.loads((ROOT/'g55440/candidates.json').read_text())['candidates']
    qs=sorted({r['prime'] for r in small}|set(sample_primes))
    high=[];joint=[];states=0;starts=0
    for q in qs:
        f=replay.sequence(q);T=len(f);assert T%2==0
        z=next(n for n in range(1,T+1) if f[n%T]==0)
        groups={}
        for n,x in enumerate(f):
            y=f[(n+1)%T]
            assert (y*y-x*y-x*x)%q == (1 if n%2==0 else q-1)
            groups.setdefault((n%2,x),set()).add(y)
        assert all(len(v)<=2 for v in groups.values())
        states+=T
        if z>=504:
            assert q in sample_primes and q in replay.primes(q) and 55440%z==0
            peak=0
            for parity in (0,1):
                freq=Counter(f[(parity+2*j)%T] for j in range(252))
                peak=max(peak,max(freq.values()))
                for start in range(parity,T,2):
                    a,b=f[start],f[(start+504)%T]
                    freq[a]-=1;freq[b]+=1
                    assert freq[b]<=2
                    peak=max(peak,freq[b]);starts+=1
            assert peak<=2
            high.append({'q':q,'rank':z,'period':T,'maximum_per_504_wide_fixed_parity_block':peak})
        if z%11==0:
            h=gcd(T,H);d=T//h
            assert d%11==0 and h%2==0
            peak=max(max(Counter(f[i::h]).values()) for i in range(h))
            assert peak<=2
            joint.append((q,z,T,d,peak))
    assert any(row[-1]==2 for row in joint)
    # Demonstrate that three hits are possible if a complete state may repeat.
    f=replay.sequence(7);T=len(f);a=2
    assert f[a]==f[(a+T)%T]==f[(a+2*T)%T]
    return {'cassini_states':states,'primes_from_catalog_and_high_rank_samples':len(qs),
       'high_rank_cyclic_windows':starts,'high_rank_samples':high,'joint_orbits_primes':len(joint),
       'joint_sample_minimum_orbit_length':min(row[3] for row in joint),
       'joint_sample_max_observed_q_cost':str(max(Fraction(row[4],row[3]) for row in joint)),
       'overwide_window_three_hit_control':{'prime':7,'positions':[a,a+T,a+2*T],'common_value':f[a]}}


if __name__=='__main__':
    primary=json.loads((ROOT/'stride55440.json').read_text())
    conditional=json.loads((ROOT/'b500-g5040.json').read_text())
    stats,H=strides(primary,conditional)
    print(json.dumps({'finite_outcomes':'inherited from the primary B500 receipts',
        'stride_and_joint_lift':stats,'wildcard_and_sample_tests':source_tests(conditional),
        'short_rank_capacities':occupancies(conditional),'cassini_and_joint_orbit_tests':cassini(H)},indent=2))
