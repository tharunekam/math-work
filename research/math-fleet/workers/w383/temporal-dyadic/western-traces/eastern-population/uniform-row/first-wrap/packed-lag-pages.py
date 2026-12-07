from pathlib import Path
import sys
r=Path('/tmp/w383-1439/wrap/first-wrap')
d=int(sys.argv[1]);wmax=int(sys.argv[2]);chunk=int(sys.argv[3]); prefix=f'PackedLag{d}'
def run(n,z):
 h=0
 for t in range(d):
  l=(n>>(2*t))&3;h|=z<<(2*t);z=(-z if l==0 else z-1 if l==1 else -z-1)&3
 return None if z&1 else h
rows=[[sum(2<<(2*t) for t in range(d))]]
while rows[-1] and len(rows)<=wmax:
 rows.append(list(dict.fromkeys(a for w in rows[-1] for s in (0,2) if (a:=run(w,s)) is not None)))
assert not rows[-1]
header=lambda n:f'prelude\nimport {n}\n\nnamespace Rule30{prefix}\nopen Rule30PackedShoot (layers next)\nopen Rule30AlignedSection (impossible)\n\n'
footer=f'\nend Rule30{prefix}\n'
last='PackedShoot';names=[]
for i in range(0,len(rows),chunk):
 name=prefix+'Page'+str(i);s=header(last);end=min(len(rows),i+chunk)
 for j in range(i,end):
  s+=f'def row{j} : List Nat := ['+','.join(hex(n) for n in rows[j])+']\n'
  if j==0:
   s+=f'theorem layer0 : layers {d} 0=row0 := by decide +kernel\n\n'
  else:
   s+=f'\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\nprivate theorem checked{j} : next {d} row{j-1}=row{j} := by decide +kernel\ntheorem layer{j} : layers {d} {j}=row{j} :=\n  (congrArg (next {d}) layer{j-1}).trans checked{j}\n\n'
 s+=footer+f'#print axioms Rule30{prefix}.layer{end-1}\n'
 (r/(name+'.lean')).write_text(s)
 last=name;names.append(name)
k=len(rows)-1
s=header(last)+f"""
theorem obstruction : impossible {k} {d} := Rule30PackedShoot.empty_implies_impossible {d} {k} layer{k}

theorem no_pair (x : Nat→Int→Bool) (ux : Rule30PairSeparation.RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (m : Nat) (age : {k}≤m+1)
    (a : Rule30PairedRecords.Agrees x (m+1)) : ¬Rule30PairedRecords.Agrees x (m+{d}+1) := by
  intro b
  obtain ⟨v,hv,w⟩:=Rule30DiagonalReturn.return_section x ux seed m {d} {k} age a b
  obtain ⟨i,hi,c⟩:=obstruction v hv
  exact Bool.noConfusion (c.symm.trans (w i hi))
"""+footer+f'#print axioms Rule30{prefix}.obstruction\n#print axioms Rule30{prefix}.no_pair\n'
(r/(prefix+'.lean')).write_text(s);names.append(prefix)
(r.parent.parent/(prefix+'.list')).write_text('\n'.join(names)+'\n')
