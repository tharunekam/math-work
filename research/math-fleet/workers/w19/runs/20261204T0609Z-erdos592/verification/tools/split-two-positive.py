"""Repackage the accepted height-two proof by its closed namespace groups."""
from pathlib import Path
import hashlib,re,shutil
v=Path(__file__).resolve().parent; out=v/'scratch-modules'
base=out/'W19SchipperusTwoPositive.lean'
saved=v/'results/W19SchipperusTwoPositive/reference/W19SchipperusTwoPositive.lean'
if not saved.exists():
    assert hashlib.sha256(base.read_bytes()).hexdigest()=='599836b9067a902d9841c60da7674f81d6c7846ac2e66827f67ab2eb6084da36'
    saved.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(base,saved)
s=saved.read_text()
header=s[:s.index('import FormalConjecturesUtil')]
beg=s.index('namespace Erdos591Proof'); end=s.index('theorem W19SchipperusTwoPositive.')
chunks=[]; buf=[]; stack=[]; names=[]
for ln in s[beg:end].splitlines():
    line=re.sub(r'^private ', '',ln)
    buf.append(line)
    m=re.match(r'^namespace ([\w.]+)',line)
    if m:stack.append(m.group(1))
    m=re.match(r'^(?:noncomputable )?(?:theorem|lemma) ([\w.]+)',line)
    if m:names.append('.'.join(stack+[m.group(1).rstrip('.')]))
    if re.match(r'^end (?:[\w.]+)\s*$',line):
        assert stack,ln
        stack.pop()
        if not stack and len(buf)>=540:
            assert names
            chunks.append((buf,names[-1]));buf=[];names=[]
assert not stack
if ''.join(buf).strip():
    if len(buf)<130:
        old,n=chunks.pop();chunks.append((old+buf,names[-1] if names else n))
    else:chunks.append((buf,names[-1]))
first='''import W19PrincipalPartition
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push'''
for i,(lines,n) in enumerate(chunks,1):
    m='W19TwoPart'+str(i)
    imports=first if i==1 else 'import W19TwoPart'+str(i-1)
    (out/(m+'.lean')).write_text(header+imports+'\n\n'+'\n'.join(lines)+'\n')
    (out/(m+'Audit.lean')).write_text('import '+m+'\n#print axioms '+n+'\n')
    print(m,len(lines),n)
base.write_text(header+'import W19TwoPart'+str(len(chunks))+'\n\n'+s[end:])
