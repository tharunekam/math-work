"""Build the optional checked-cache variant separately from the live stock candidate."""
from pathlib import Path
import re
p=Path(__file__).resolve().parent
owner=(2,3,23,11,13,5,7,17,19,29,31)
pure=(p/'Owner36RawBenchmark.lean').read_text()
params=pure[pure.index('def parameters'):pure.index('structure Test')]
params=re.sub(r'^def ', 'private def ',params,flags=re.M)
sources=[]
for q in owner:
    sources.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem pairRow_pass_{q} : pairRowOK {q} = true := by decide +kernel')
sources.append('private theorem pairRow_pass (p : Nat) (hp : p ∈ pivotOwners) : pairRowOK p = true := by\n  simp only [pivotOwners, List.mem_cons, List.not_mem_nil, or_false] at hp\n  rcases hp with '+' | '.join('rfl'for _ in owner)+'\n'+'\n'.join(f'  · exact pairRow_pass_{q}'for q in owner))
bridge=params+(p/'FastPivotBridge.fragment').read_text().replace('-- PREPARED_ROW_GUARDS','\n\n'.join(sources))
base_path=next((p/'submission'/'proofs').glob('*.lean'))
base=base_path.read_text()
assert base.count('def deadIdx (N')==1
pos=base.index('def deadIdx (N')
base=base[:pos]+bridge+'\n\n'+base[pos:]
base=base.replace('candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank','candidateMask remainingChoices remainingGap divisorChoices checkedRanks prepareTest PreparedTest calculateRank',1)
base=base.replace('| some pivot => deadAt N state unsel pivot','| some pivot => fastDeadAt N state unsel pivot',1)
tag='· rename_i pivot hk\n    exact fun a => Or.inl (stateMask_dead'
assert base.count(tag)==1
base=base.replace(tag,'· rename_i pivot hk\n    rw [fastDeadAt_eq] at h\n    exact fun a => Or.inl (stateMask_dead')
dest=p/'alternative'/'proofs'/base_path.name
dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(base)
print(len(base.encode()),dest)
