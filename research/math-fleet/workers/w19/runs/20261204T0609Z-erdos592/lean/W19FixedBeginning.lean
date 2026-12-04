/- SPDX-License-Identifier: Apache-2.0 -/
import W19EarlyFamilyFinish

namespace W19FixedBeginning
open W19FixedOpenings W19GlobalTurns W19FamilyReduction W19FixedPairTurns W19FirstEight

theorem first8 {k} (g : Fixed k) (floor : ℕ) (w : RootWin g.f g.pay floor) :
    Holds g (a [T]).slot (b [S]).slot (c []).slot false false false := by
  have h0 : Holds g initial initial initial true true true :=
    ⟨(),(),(),⟨floor,floor,floor⟩,w,w,w⟩
  have h1 := stepA g T (a [T,T,T])
    (fun L R _ u v f hl hr => ⟨(),openA g.mono L R u v f hl hr⟩) h0
  have h2 := stepB g T (b [T,S,S])
    (fun L R _ u v f hl hr => ⟨(),openB g.mono L R u v f hl hr⟩) h1
  have h3 := stepC g T (c [T])
    (fun L R _ u v f hl hr => ⟨(),openC g.mono L R u v f hl hr⟩) h2
  have h4 := stepA g T (a [T,T]) (nextLeaf g.mono (a [T,T,T]) T _ rfl) h3
  have h5 := stepB g T (b [S,S]) (nextLeaf g.mono (b [T,S,S]) T _ rfl) h4
  have h6 := stepC g T (c []) (nextLeaf g.mono (c [T]) T _ rfl) h5
  have h7 := stepA g T (a [T]) (nextLeaf g.mono (a [T,T]) T _ rfl) h6
  exact stepB g S (b [S]) (nextLeaf g.mono (b [S,S]) S _ rfl) h7

end W19FixedBeginning
