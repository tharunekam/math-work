import importlib.util,json,math,pathlib
from collections import Counter
here=pathlib.Path(__file__).resolve().parent
def module(name,file):
    spec=importlib.util.spec_from_file_location(name,here/file)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
prime=module('prime_exponents','unbounded-cube.py')
frozen=module('frozen_cofactor','frozen-cofactor.py')
p_shapes=[(2,3),(3,3),(5,3),(7,3),(2,4),(2,5),(2,6),(3,4)]
h_shapes=[6,10,12,14,15,18,20,21,22,24]
def collect(cached):
    packet={'prime':[],'fixed':[]}
    def rows(path):return [json.loads(x) for x in pathlib.Path(path).read_text().splitlines()]
    for p,a in p_shapes:
        qs=[q for q in range(2,(4 if p==2 else 2)*p**a+1) if q!=p and prime.prime(q)]
        if cached:
            raw=rows(f'unbounded-{p}-{a}.jsonl')
            if p!=2 and a==3:raw+=rows(f'unbounded-small-{p}.jsonl')
            data=sorted(raw,key=lambda r:r['q'])
        else:data=[prime.at(p,q,a) for q in qs]
        assert [r['q'] for r in data]==qs and all(not r['six'] for r in data)
        packet['prime'].append({'p':p,'a':a,'q_rows':[[r[k] for k in ('q','cutoff','short_rows','line_pairs','large_intersections','max_low')] for r in data]})
    for h in h_shapes:
        d=frozen.domains(h);t=frozen.cutoff(h,d)
        qs=[q for q in range(2,t+1) if h%q and prime.prime(q)]
        data=rows(f'frozen-{h}.jsonl')[1:] if cached else [frozen.run(h,q,t,d) for q in qs]
        assert [r[0] for r in data]==qs and all(not r[5] for r in data)
        packet['fixed'].append({'H':h,'threshold':t,'q_rows':[r[:5] for r in data]})
    return packet
if __name__=='__main__':
    import sys
    r=collect('--cached' in sys.argv)
    if '--cached' in sys.argv:print(json.dumps(r,separators=(',',':')))
    else:
        assert r==json.loads((here/'one-free-prime-results.json').read_text())
        print('all eight prime powers and ten composite cofactors exactly reproduced')
