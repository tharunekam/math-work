"""Verify input identities, curve coverage, gcd/status receipts, and positive controls without dependencies."""
import hashlib
import itertools
import json
import math
import re
from pathlib import Path

root = Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def data(name):
    return json.loads((root/name).read_text())
def lines(name):
    return [json.loads(row) for row in (root/name).read_text().splitlines()]

targets={}
for p in (2657,3761):
    a,b=(2**p+z*2**((p+1)//2)+1 for z in (-1,1))
    assert a*b==4**p+1 and math.gcd(a,b)==1 and a%5 and b%25==5*(b//5%5) and b%5==0
    assert math.gcd(a*b//5,5)==1
    targets[p,-1]=a
    targets[p,1]=b//5

inputs=[dict(p=p,sign=s,divided_by=5 if s==1 else 1,bits=n.bit_length(),digits=len(str(n)),
             sha256_lowercase_hex=hashlib.sha256(format(n,'x').encode()).hexdigest()) for (p,s),n in targets.items()]
groups=[]
def covered(rows,sigmas):
    expected={(p,s,g) for p,s in targets for g in sigmas}
    assert len(rows)==len(expected) and set(rows)==expected

pilot=lines('pilot.jsonl')
assert pilot[0]['sympy']=='1.14.0'
markers=[]
for r in pilot[1:]:
    p,s=r['p'],1 if r['sign']=='+' else -1
    n=targets[p,s]
    assert r['n_hex_sha256']==hashlib.sha256(format(n,'x').encode()).hexdigest()
    assert r['divide']==(5 if s==1 else 1)
    assert (r['B1'],r['B2'],r['gcd_calls'],r['factor'])==(400,4000,[1,1],None)
    markers.append((p,s,r['sigma']))
covered(markers,[11,17])
groups.append(dict(implementation='Stock SymPy 1.14.0',B1=400,B2=4000,sigma=[11,17],curves=len(markers),
                   gcd_verdict='Every recorded stage-1 and stage-2 gcd is 1',sum_curve_wall_seconds=round(sum(r['seconds'] for r in pilot[1:]),3)))

for name,b1,b2,sigmas in [('gmp-initial',2000,40000,[13,19,23,29,31,37,41,43]),
                           ('gmp-medium',10000,400000,list(range(81,113)))]:
    markers=[];sec=0
    for line in (root/(name+'.tsv')).read_text().splitlines():
        p,s,d,g,B1,B2,setup,stage1,stage2,f,elapsed=line.split('\t')
        p,s,d,g,B1,B2=map(int,(p,s,d,g,B1,B2))
        assert d==(5 if s==1 else 1) and (b1,b2)==(B1,B2)
        assert (setup,stage1,stage2,f)==('1','1','1','1')
        sec+=float(elapsed); markers.append((p,s,g))
    covered(markers,sigmas)
    batch=dict(implementation='GMP Montgomery C++',B1=b1,B2=b2,sigma=sigmas,curves=len(markers),
               gcd_verdict='Every setup, stage-1 and stage-2 gcd is 1',sum_curve_cpu_seconds=round(sec,3))
    if name=='gmp-medium':batch['resource']=data('gmp-medium-resource.json')
    groups.append(batch)

rawfiles=[];markers=[]
stockname='stock-50000-201-208'
for r in lines(stockname+'.jsonl'):
    p,s,g=r['p'],r['sign'],r['sigma']
    assert (r['B1'],r['B2'],r['divide'])==(50000,2500000,5 if s==1 else 1)
    assert r['returncode']==0 and r['reported_factor'] is None and r['proper_factor'] is None
    raw=root/r['log'];rawfiles.append(raw)
    body=raw.read_text()
    assert 'GMP-ECM 7.0.5 ' in body and f'Using B1=50000, B2=2500000, polynomial x^1, sigma=0:{g}' in body
    assert re.search(r'Step 1 took \d+ms',body) and re.search(r'Step 2 took \d+ms',body)
    assert 'Factor found' not in body
    m=re.search(r'Input number is ([0-9.]+) \((\d+) digits\)',body)
    num=str(targets[p,s]);assert m and int(m[2])==len(num)
    given=m[1].split('...')
    assert (m[1]==num if len(given)==1 else len(given)==2 and num.startswith(given[0]) and num.endswith(given[1]))
    markers.append((p,s,g))
covered(markers,range(201,209))
groups.append(dict(implementation='Debian GMP-ECM 7.0.5+ds-1',B1=50000,B2=2500000,sigma=list(range(201,209)),curves=len(markers),
                   gcd_verdict='All 32 returned ECM_NO_FACTOR_FOUND after both stages; unmodified CLI does not print intermediate numeric gcds.',
                   resource=data(stockname+'.resource.json')))

controls=data('independent-controls.json')
assert controls['number']==1000003*1000033
cases={int(row[3]):row for row in [ln.split('\t') for ln in (root/'composite.tsv').read_text().splitlines()]}
for sig,expected in [(11,[1000033]),(17,[1,1000003]),(18,[1,1000033])]:
    r=controls['runs'][str(sig)]
    assert expected==r['gcd_calls']==[int(c) for c in cases[sig][7:9] if c!='NA']
    assert r['factor']==int(cases[sig][9])==expected[-1] and controls['number']%r['factor']==0
assert 'Factor found in step 2: 1000003' in (root/'stock-control.log').read_text()
assert int((root/'stock-control.status').read_text())==14
files=['ecm.cpp','control-input.patch','run_sympy.py','capture.py','stock_run.py','verify.py','README.md','pilot.jsonl','gmp-initial.tsv','gmp-medium.tsv','gmp-medium-resource.json',stockname+'.jsonl',stockname+'.resource.json','independent-controls.json','composite.tsv','stock-build.json','stock-control.log','stock-control.status','test.tsv']
files += [str(p.relative_to(root)) for p in sorted(rawfiles)]
assert sum(g['curves'] for g in groups)==200
report=dict(total_curves=200,curves_per_wing=50,proper_factors=0,inputs=inputs,batches=groups,
    controls='Stock SymPy and C++ match stage-1 gcd at sigma 11 and stage-2 gcds at sigmas 17 and 18 on 1000003*1000033. Stock GMP-ECM reproduces sigma 17.',
    stopped_after='Stock sigma 208. No further curves launched. To avoid overlap at the same bounds start at sigma 209.',
    source_and_log_sha256={f:sha(root/f) for f in files})
(root/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print('Verified 200 curves, 50 on each of four normalized inputs; 0 proper factors. All three independent positive controls matched.')
