from pathlib import Path
import sys
r=Path('/tmp/w383-1439/wrap/first-wrap')
d=int(sys.argv[1]); start=[sum(2<<(2*i) for i in range(d))]
rows=[start]
def follow(w,z):
    n=0
    for i in range(d):
        l=(w>>(2*i))&3
        n|=z<<(2*i)
        z=((-z) if l==0 else z-1 if l==1 else -z-1)&3
    return None if z%2 else n
for t in range(3200):
    if not start:break
    start=list(dict.fromkeys(u for n in start for z in (0,2) if (u:=follow(n,z)) is not None))
    rows.append(start)
assert not start
out=f'prelude\nimport SectionShoot\n\nnamespace Rule30SectionLag{d}\nopen Rule30SectionShoot (History layers next)\nopen Rule30PairSeparation (RuleLaw)\nopen Rule30PairedRecords (Agrees)\n\n'
out+='private def decode : Nat → Nat → History\n  | 0,_ => []\n  | d+1,n => (n.testBit 0,n.testBit 1)::decode d (n/4)\n\n'
for i,z in enumerate(rows):
    out+=f'private def row{i} := ('+'['+','.join(hex(x) for x in z)+f'] : List Nat).map (decode {d})\n'
out+='\nset_option maxRecDepth 100000 in\n'+f'private theorem layer0 : layers {d} 0=row0 := by decide +kernel\n'
for i in range(1,len(rows)):
    out+=f'\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\nprivate theorem step{i} : next row{i-1}=row{i} := by decide +kernel\nprivate theorem layer{i} : layers {d} {i}=row{i} :=\n  (congrArg next layer{i-1}).trans step{i}\n'
k=len(rows)-1
out+=f"""
theorem obstruction : Rule30AlignedSection.impossible {k} {d} :=
  Rule30SectionShoot.empty_implies_impossible {d} {k} layer{k}

theorem no_pair (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m : Nat) (age : {k}≤m+1) (a : Agrees x (m+1)) : ¬Agrees x (m+{d}+1) := by
  intro b
  obtain ⟨v,hv,white⟩:=Rule30DiagonalReturn.return_section x ux seed m {d} {k} age a b
  obtain ⟨j,hj,black⟩:=obstruction v hv
  exact Bool.noConfusion (black.symm.trans (white j hj))

end Rule30SectionLag{d}
#print axioms Rule30SectionLag{d}.obstruction
#print axioms Rule30SectionLag{d}.no_pair
"""
(r/f'SectionLag{d}.lean').write_text(out)
