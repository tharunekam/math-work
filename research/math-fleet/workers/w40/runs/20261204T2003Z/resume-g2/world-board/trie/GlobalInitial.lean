import GlobalPrefix14

namespace W40TrieGlobalInitial
open W40PackedBoard W40SharedWorlds W40Joint

theorem width : W40SharedWorlds.size members = 17329 := GlobalPrefix14.size_all

def normalized : {b : Board // populate members 0 ⟨W40SharedWorlds.size members,.empty⟩ = b} :=
  ⟨GlobalSeed14.s1888.val, by rw [width]; exact GlobalPrefix14.exact_initial⟩

set_option maxRecDepth 16384 in
theorem good (v : Nat → Bool) (world : Nat) (legal : AllFit v world 0 members) :
    Good v world normalized.val := by
  rw [← normalized.property]
  exact populate_good members v world 0 ⟨W40SharedWorlds.size members,.empty⟩ (W40MaskTrie.empty_good v world) legal

end W40TrieGlobalInitial
#print axioms W40TrieGlobalInitial.width
#print axioms W40TrieGlobalInitial.normalized
#print axioms W40TrieGlobalInitial.good
