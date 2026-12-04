"""Split the unchanged accepted proof bodies into the author's six sections.

It exposes former private declarations inside the original file namespace so
the next section can import them. No theorem premise or proof is synthesized.
The six sections and the final corollary must all be recompiled and audited.
"""
from pathlib import Path
import hashlib,re,shutil
v=Path(__file__).resolve().parent
out=v/'scratch-modules'; base=out/'W19ChangPositive.lean'
original=v/'results/W19ChangPositive/attempt-01-monolithic/W19ChangPositive.lean'
if not original.exists():
    original.parent.mkdir(parents=True,exist_ok=True)
    if hashlib.sha256(base.read_bytes()).hexdigest()!='784fecea6b018cd36b0ba3349bd91a3b4d77d0893cf69524debca724e5f8521c':
        raise ValueError('Unexpected monolithic source')
    shutil.copyfile(base,original)
    for n in ['compile.log','receipt.json']:
        shutil.copyfile(original.parent.parent/n,original.parent/n)
s=original.read_text()
header=s[:s.index('import FormalConjecturesUtil')]
starts=[m.start() for m in re.finditer(r'^/\- ### Section [1-6]:',s,flags=re.M)]
assert len(starts)==6
end=s.rindex('end Erdos590Finite')
tail=s[end+len('end Erdos590Finite'):].lstrip()
starts.append(end)
narrow='''import W19PrincipalPartition
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.AtTopBot.Basic'''
for i,(beg,finish) in enumerate(zip(starts,starts[1:]),start=1):
    body=s[beg:finish]
    body=re.sub(r'^private ', '',body,flags=re.M)
    imp=narrow if i==1 else 'import W19ChangPart'+str(i-1)
    contents=header+imp+'\n\nnamespace Erdos590Finite\nopen Cardinal Ordinal Filter Set\nopen scoped Classical\n\n'+body+'end Erdos590Finite\n'
    module='W19ChangPart'+str(i)
    (out/(module+'.lean')).write_text(contents)
    lemmas=re.findall(r'^(?:theorem|lemma) ([\w\u0080-\uFFFF]+)',body,re.M)
    assert lemmas
    (out/(module+'Audit.lean')).write_text('import '+module+'\n#print axioms Erdos590Finite.'+lemmas[-1]+'\n')
    print(module,len(body.splitlines()),lemmas[-1])
base.write_text(header+'import W19ChangPart6\n\n'+tail)
