"""Cover all sixteen possible squareclasses at the original parameter 20997716."""
from pathlib import Path
from math import prod,isqrt
from collections import Counter
import base64,gzip,json
root=Path(__file__).resolve().parent
read=lambda n:json.loads((root/n).read_bytes())
t=20997716;A=[1,12*t+7,12*t*t+19*t+8]
classes=next(z['classes'] for z in read('integral-classes.json') if z['t']==t)
elementary=read(f'elementary-classes-{t}.json')
assert len(classes)==16 and elementary['classes']==sorted(q['squarefree'] for q in classes)
stream=json.loads(gzip.decompress(base64.b64decode((root/f'stream-obstructions-{t}.json.gz.b64').read_bytes())))
points=[];results=[]
for j,c in enumerate(classes):
    ds=c['squarefree'];entry=dict(class_id=j,squarefree=ds)
    if j in (0,1,11,12):
        r=read(f'anchored-complete-{t}-{j}.json');s=stream[f'stream-class-{t}-{j}.json']
        assert r['abc']==s['abc']==A and r['squarefree']==s['squarefree']==ds and r['possible_exponents']==[0]
        assert sorted([q[:2] for q in s['surviving']])==r['surviving_labels'] and not s['finite_marks']
        entry.update(method='anchored norm stream',points=r['marks'])
    elif j in (3,4,8,9):
        s=stream[f'stream-class-{t}-{j}.json'];assert s['abc']==A and s['squarefree']==ds and not s['surviving'] and not s['finite_marks']
        entry.update(method='continued-fraction stream obstruction',points=[])
    elif j==14:
        s=read(f'indexed-class-{t}-{j}.json');assert s['abc']==A and s['squarefree']==ds and not s['surviving'] and len(s['proof'])==s['seeds']
        entry.update(method='reduced norm representatives',points=[])
    elif j==6:
        r=read(f'paired-source-{t}-{j}.json');s=read(f'paired-source-replay-{t}-{j}.json')
        assert r['squarefree']==ds and r['abc']==A and r['gap']['gap_digest']==s['digest'] and r['gap']['pairs']==3==s['pairs']
        assert r['height_start']+1000<r['exponent_bound'] and 8000*int(s['maximum_denominator'])<10**r['finite_exponent']
        entry.update(method='two norm projections',points=r['marks'])
    else:
        r=read(f'compact-obstruction-{t}-{j}.json');s=read(f'compact-replay-{t}-{j}.json')
        assert r['squarefree']==ds and r['abc']==A and r['expected_ideals']==s['all_ideals']==27 and not r['missing'] and [q[0] for q in r['proof']]==list(range(1,28))
        entry.update(method='compact ideal-power obstruction',D=r['D'],counts=dict(Counter(q[1][0] for q in r['proof'])),points=[])
    for x,y in entry['points']:
        w=[1+x*a for a in A];assert x>0 and y>0 and y*y==prod(w) and all(v%d==0 and isqrt(v//d)**2==v//d for v,d in zip(w,ds))
        points.append([x,y])
    results.append(entry)
points.sort();assert [x for x,y in points]==[20997716,39541976,83990865,401410073,9404654113452954317062694175881284173836]
out=dict(t=t,coefficients=A,points=points,classes=results,positive_inputs=len(points));(root/f'complete-source-{t}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(points,flush=True)
src='import Init\n\nnamespace Sadowski20997716\n\ndef value (x : Nat) : Nat := (1+x)*(1+251972599*x)*(1+5290849325556484*x)\n\ntheorem five_marks :\n    '+' ∧\n    '.join(f'value {x} = {y}^2' for x,y in points)+' := by decide\n\n#print axioms five_marks\nend Sadowski20997716\n'
(root/'FiveSource20997716.lean').write_text(src)
