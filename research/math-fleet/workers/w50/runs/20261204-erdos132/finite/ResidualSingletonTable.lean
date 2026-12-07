module
prelude
public import ResidualSingletonBudget
public section
namespace Erdos132.ResidualSingletonTable
open Erdos132.ResidualSingletonBudget
set_option maxRecDepth 65536
set_option maxHeartbeats 0

@[expose] def root5359 : Model := ⟨[0,0,0,0,0,1,0,0,2,0,2,0,1,1,1],[[1,0,2,0,2,4],[1,2,0,0,4,2]],[0,2,0,0]⟩
theorem pass5359 : passes root5359=true := by decide +kernel

@[expose] def root5364 : Model := ⟨[0,0,0,1,1,0,1,0,1,1,1,0,2,2,2],[[1,1,2,1,1,4],[1,2,1,1,4,1],[2,1,1,4,1,1]],[0,16,16,0,0,16,0,0,0]⟩
theorem pass5364 : passes root5364=true := by decide +kernel

@[expose] def root5370 : Model := ⟨[0,0,1,0,0,0,0,0,1,0,1,0,2,2,2],[[0,1,2,4,0,1],[0,2,1,4,1,0],[1,0,2,1,0,4],[1,2,0,1,4,0],[2,0,1,0,1,4],[2,1,0,0,4,1]],[0,1,4,16,16,0,0,0,16,4,0,16,0,0,0,0,1,16,0,0,0,0,16,1,0,0,0,0,0,4,0,0,0,0,0,0]⟩
theorem pass5370 : passes root5370=true := by decide +kernel

@[expose] def root5373 : Model := ⟨[0,0,1,0,0,1,0,0,2,0,2,0,2,2,2],[[2,0,2,0,2,4],[2,2,0,0,4,2],[4,1,1,2,0,0]],[0,4,0,0,0,0,0,0,0]⟩
theorem pass5373 : passes root5373=true := by decide +kernel

@[expose] def root5401 : Model := ⟨[0,0,1,2,3,0,3,1,2,2,3,1,1,1,1],[[2,3,4,3,2,0],[3,4,2,2,0,3],[4,2,3,0,3,2]],[0,16,16,0,0,16,0,0,0]⟩
theorem pass5401 : passes root5401=true := by decide +kernel

@[expose] def root5420 : Model := ⟨[0,1,1,2,2,0,0,0,0,2,2,1,1,2,1],[],[]⟩
theorem pass5420 : passes root5420=true := by decide +kernel
theorem empty5420 : root5420.stars=[] := rfl

@[expose] def root5428 : Model := ⟨[0,1,1,2,2,2,2,3,3,1,2,0,0,2,3],[],[]⟩
theorem pass5428 : passes root5428=true := by decide +kernel
theorem empty5428 : root5428.stars=[] := rfl

@[expose] def root5445 : Model := ⟨[0,1,2,0,2,2,1,2,0,2,1,0,0,1,1],[[1,1,0,0,2,4],[1,1,0,0,4,2],[1,1,0,4,2,2],[1,1,4,0,2,2],[1,4,0,0,2,2],[4,1,0,0,2,2]],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem pass5445 : passes root5445=true := by decide +kernel

@[expose] def root5450 : Model := ⟨[0,1,2,1,0,2,1,3,0,0,1,3,3,3,3],[[2,3,3,2,3,4],[2,3,3,2,4,3],[3,1,3,1,4,3],[3,2,2,3,3,4],[3,2,2,3,4,3],[3,3,0,0,3,4],[4,2,2,3,0,1]],[0,0,0,0,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem pass5450 : passes root5450=true := by decide +kernel

@[expose] def root5453 : Model := ⟨[0,1,2,2,1,2,1,1,2,1,0,2,2,0,1],[],[]⟩
theorem pass5453 : passes root5453=true := by decide +kernel
theorem empty5453 : root5453.stars=[] := rfl

@[expose] def root5469 : Model := ⟨[0,1,2,3,3,3,3,2,1,3,0,2,1,0,3],[[0,4,3,3,2,1],[1,3,4,3,0,2],[2,3,3,4,1,0],[3,1,2,0,3,4],[3,2,0,1,4,3],[4,0,1,2,3,3]],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem pass5469 : passes root5469=true := by decide +kernel

@[expose] def root5471 : Model := ⟨[0,0,0,0,0,0,1,2,2,0,0,0,0,2,2,2,1,0,0,1,2],[],[]⟩
theorem pass5471 : passes root5471=true := by decide +kernel
theorem empty5471 : root5471.stars=[] := rfl

@[expose] def root5483 : Model := ⟨[0,0,1,2,2,1,1,0,2,1,2,2,1,2,0,1,0,2,0,0,1],[],[]⟩
theorem pass5483 : passes root5483=true := by decide +kernel
theorem empty5483 : root5483.stars=[] := rfl

end Erdos132.ResidualSingletonTable
#print axioms Erdos132.ResidualSingletonTable.pass5359
#print axioms Erdos132.ResidualSingletonTable.pass5364
#print axioms Erdos132.ResidualSingletonTable.pass5370
#print axioms Erdos132.ResidualSingletonTable.pass5373
#print axioms Erdos132.ResidualSingletonTable.pass5401
#print axioms Erdos132.ResidualSingletonTable.pass5420
#print axioms Erdos132.ResidualSingletonTable.pass5428
#print axioms Erdos132.ResidualSingletonTable.pass5445
#print axioms Erdos132.ResidualSingletonTable.pass5450
#print axioms Erdos132.ResidualSingletonTable.pass5453
#print axioms Erdos132.ResidualSingletonTable.pass5469
#print axioms Erdos132.ResidualSingletonTable.pass5471
#print axioms Erdos132.ResidualSingletonTable.pass5483
