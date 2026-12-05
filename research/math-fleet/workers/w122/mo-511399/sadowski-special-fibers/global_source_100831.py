"""Assemble the exhaustive squareclass proof for every positive integral input."""
from pathlib import Path
from math import prod,isqrt
import json
root=Path(__file__).resolve().parent
def read(name):return json.loads((root/name).read_bytes())
def certificate():
    t=100831;A=[1,12*t+7,12*t*t+19*t+8]
    s=next(z for z in read('integral-classes.json') if z['t']==t)
    raw=read('elementary-classes-100831.json')
    assert raw['abc']==A and raw['additional']==raw['eliminated']==[]
    rows=s['classes'];assert len(rows)==14 and sorted(z['squarefree'] for z in rows)==raw['classes']
    points=[];ledger=[]
    for j,z in enumerate(rows):
        d=z['squarefree'];entry=dict(id=j,squarefree=d)
        if j in (0,2,12):
            r=read(f'paired-source-{t}-{j}.json');q=read(f'paired-source-replay-{t}-{j}.json')
            assert r['abc']==A and r['squarefree']==d and r['gap']['pairs']==q['pairs']
            assert r['gap']['gap_digest']==q['digest'] and r['gap']['max_q']==q['maximum_denominator']
            assert r['height_start']<10**186 and 8000*int(q['maximum_denominator'])<10**r['finite_exponent']
            entry.update(method='two norm projections',orbit_pairs=q['pairs'],norm_candidates=r['norms'],points=r['marks'])
        elif j in (1,10):
            r=read(f'class-{t}-{j}-complete.json');e=read(f'exponent-source-{t}-{j}-positive.json')
            base=read('orbit-source-100831-1.json') if j==1 else read('indexed-class-100831-10.json')['result']
            assert base['abc']==r['abc']==A and base['squarefree']==r['squarefree']==d and len(base['surviving'])==2
            H=r['exponent_abs_less_than'];B=e['final_modulus'];res=e['final_residues']
            assert H<B and set(n for n in res if min(n,B-n)<H)=={0}
            entry.update(method='modular exponent lifting',representatives=base['seeds'],stages=len(e['steps']),checks=len(e['initial'][2])+sum(len(y[1]) for y in e['steps']),points=[r['point']])
        else:
            z=read(f'indexed-class-{t}-{j}.json');r=z['result'];assert z['remaining']==0 and r['surviving']==[]
            assert r['abc']==A and r['squarefree']==d and [n for n,L,cs in r['proof']]==list(range(r['seeds']))
            entry.update(method='complete modular orbit obstruction',representatives=r['seeds'],points=[])
        for n,y in entry['points']:
            rr=[1+a*n for a in A];assert n>0 and y>0 and y*y==prod(rr)
            assert all(w%u==0 and isqrt(w//u)**2==w//u for w,u in zip(rr,d))
            points.append([n,y])
        ledger.append(entry)
    expected=[100831,189881,403325,1927583,24014109457033119593210430431]
    assert [n for n,y in sorted(points)]==expected
    return dict(t=t,coefficients=A,points=sorted(points),positive_inputs=len(points),elementary_candidates=raw['stages'][0][1],classes=ledger)
if __name__=='__main__':
    z=certificate();(root/'complete-source-100831.json').write_text(json.dumps(z,separators=(',',':'))+'\n');print(z['points'],flush=True);print('Eliminated',sum(s.get('representatives',0) for s in z['classes'] if not s['points']),'unmarked representatives',flush=True)
