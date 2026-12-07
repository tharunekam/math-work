"""Join kernel-checked transitions; the actual, unaltered dual ledger is the input."""
import json
import sys
from pathlib import Path

def assemble(bounds_path,destination):
    blocks=json.loads(Path(bounds_path).read_bytes())
    assert blocks[0][0]==0 and sum(n for _,n in blocks)==1517
    assert all(i+n==j for (i,n),(j,_) in zip(blocks,blocks[1:]))
    n=len(blocks)
    text='import DualInitial53\nimport DualFinalBox53\n'
    text+=''.join(f'import DualStep{i:02d}\n' for i in range(n))
    text+='''
namespace Erdos28.Sparse53.Cert53

set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

private theorem run_append (s : State) (a b : List Weighted) :
    run s (a ++ b) = run (run s a) b := by
  simp only [run,List.foldl_append]

private theorem partition : ledger =
    '''+' ++\n    '.join(f'batch {i} {n0}' for i,n0 in blocks)+' := by rfl\n'
    text+=f'''
theorem finalState_eq : finalState = state{n:02d} := by
  unfold finalState
  rw [initialState, partition]
  simp only [List.map_append,run_append]
'''
    for i in range(n):text+=f'  rw [step{i:02d}]\n'
    text+='''
theorem actual_box : finalState.coeff.boxMin lo hi = -114104894902444616198194649541 := by
  rw [finalState_eq,packedBox]

theorem strict_gap : -((53:ℤ)^2)*(10^26) < finalState.rhs+finalState.coeff.boxMin lo hi := by
  rw [actual_rhs,actual_box]
  norm_num

end Erdos28.Sparse53.Cert53

#print axioms Erdos28.Sparse53.Cert53.strict_gap
'''
    Path(destination).write_text(text)

if __name__=='__main__':assemble(*sys.argv[1:])
