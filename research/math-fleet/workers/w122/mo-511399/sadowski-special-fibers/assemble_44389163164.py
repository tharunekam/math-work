"""Assemble the eight disjoint all-height results and generate the exact Lean witnesses."""
from pathlib import Path
from math import prod,isqrt
import json,base64,gzip
root=Path(__file__).resolve().parent
t=44389163164;A=[1,12*t+7,12*t*t+19*t+8]
def read(name):return json.loads((root/name).read_bytes())
elem=read(f'elementary-classes-{t}.json')
tree=read(f'local-tree-{t}.json')
classes=next(z['classes'] for z in read('integral-classes.json') if z['t']==t)
assert sorted(c for c,_ in tree)==elem['classes'] and sorted(c for c,fail in tree if not fail)==sorted(z['squarefree'] for z in classes)
assert len(elem['classes'])==11 and elem['stages'][0]==['pair_support',524288] and len(classes)==8
stream=json.loads(gzip.decompress(base64.b64decode((root/f'stream-obstructions-{t}.json.gz.b64').read_bytes())))[f'stream-class-{t}-0.json']
out=[];ms=[];anchors=[]
for j,cl in enumerate(classes):
    ds=cl['squarefree'];r=dict(class_id=j,squarefree=ds)
    if j==0:
        a=read(f'anchored-complete-{t}-0.json');assert stream['abc']==a['abc']==A and stream['squarefree']==a['squarefree']==ds
        assert a['possible_exponents']==[0] and not a['marks'] and not stream['finite_marks']
        assert sorted(n[:2] for n in stream['surviving'])==a['surviving_labels']
        r.update(method='continued-fraction streams',marks=[])
    elif j==7:
        a=read(f'paired-source-{t}-7.json');s=read(f'paired-source-replay-{t}-7.json')
        assert a['abc']==A and a['squarefree']==ds and s['pairs']==a['gap']['pairs']==3
        assert s['digest']==a['gap']['gap_digest'] and 8000*int(s['maximum_denominator'])<10**a['finite_exponent']
        r.update(method='two independent quadratic fields',marks=a['marks'])
    else:
        s=read(f'split-replay-{t}-{j}.json');a=read(f'split-obstruction-{t}-{j}.json')
        assert (a['abc'],a['squarefree'],a['D'],a['labels'])==(A,ds,s['D'],s['ideal_labels'])
        assert s['excluded']+len(s['surviving'])==s['ideal_labels'] and s['surviving']==a['surviving']
        if s['marks']:
            anchor=read(f'split-anchor-{t}-{j}.json');assert anchor['rs']==[0]
            anchors.append((j,anchor['cut'],anchor['B']))
        r.update(method='split-prime ideal basis',labels=s['ideal_labels'],marks=s['marks'])
    for x,y in r['marks']:
        forms=[1+c*x for c in A]
        assert x>0 and y>0 and y*y==prod(forms) and all(q%d==0 and isqrt(q//d)**2==q//d for q,d in zip(forms,ds))
        ms.append((x,y))
    out.append(r)
ms.sort()
assert [x for x,y in ms]==[44389163164,83591720288,177556652657,848580706169,397070171217282688841185518301682336209454005895544406484]
(root/f'complete-source-{t}.json').write_text(json.dumps(dict(t=t,abc=A,positive_inputs=len(ms),points=ms,classes=out),separators=(',',':'))+'\n')
src='''import Init

namespace Sadowski44389163164

theorem isolate {n s r B H : Int} (positive : 0 < H) (room : 2*H < B)
    (small : -H < n ∧ n < H) (zero : r=0) (residue : n%B=(s*r)%B) : n=0 := by
  rw [zero,Int.mul_zero,Int.zero_emod] at residue
  by_cases h : 0≤n
  · have e : n%B=n := Int.emod_eq_of_lt h (by omega)
    omega
  · have e : (n+B)%B=n+B := Int.emod_eq_of_lt (by omega) (by omega)
    have same : (n+B)%B=n%B := by rw [Int.add_emod]; simp
    omega

'''
for j,H,B in anchors:
    src+=f'theorem class{j}_exponent {{n s : Int}} (bound : -{H}<n ∧ n<{H})\n    (residue : n%{B}=(s*0)%{B}) : n=0 :=\n  isolate (by decide) (by decide) bound rfl residue\n\n'
src+=f'def value (x : Nat) := (1+x)*(1+{A[1]}*x)*(1+{A[2]}*x)\n\ntheorem five_marks :\n    '+' ∧\n    '.join(f'value {x} = {y}^2' for x,y in ms)+' := by decide\n\n#print axioms five_marks\n#print axioms isolate\nend Sadowski44389163164\n'
(root/'FiveSource44389163164.lean').write_text(src);print(ms)
