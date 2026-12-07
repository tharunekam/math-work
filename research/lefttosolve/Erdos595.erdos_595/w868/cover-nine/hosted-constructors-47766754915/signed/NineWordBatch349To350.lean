module
prelude
public import W868Draft.NineMaskWordLeaves
public import W868Draft.NineCatalogueData

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


namespace W868.NineMasks.WordCore12799764998
open W868.NineMasks W868.NineMasks.Words W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,2,7),(0,2,8),(0,6,7),(1,2,7),(1,2,8),(1,5,8),(3,4,5),(3,4,6),(3,5,8),(4,6,7)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 12799764998 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gate_code : legalWord triangles = 53069729278120673683010243714004028704960788720073166367713324702896262746122135480372582063987445221888389870423225095192965571715404174213513215 := by decide
private theorem proper187920 : Proper 12799764998 187920 := by decide
private theorem blocker187920 : blockWord 187920 = 13404329899351172301321274637812090602337191595471914280918889933159091392557310998248179652099601774697898345770394499037636227677797732840800122839236608 := by decide
private theorem proper242832 : Proper 12799764998 242832 := by decide
private theorem blocker242832 : blockWord 242832 = 13407794290839545512620239666324993120501128266462163193314500952779998224365474168564400713388905093968845016255620155518629111023651509457435739866267648 := by decide
private theorem proper256080 : Proper 12799764998 256080 := by decide
private theorem blocker256080 : blockWord 256080 = 13404725443623080734303110244194319938840543070069093959900320160647815007077099667551500529738862248922194887028145920594495874550867864497525628755509248 := by decide
private theorem proper256272 : Proper 12799764998 256272 := by decide
private theorem blocker256272 : blockWord 256272 = 13404317868132256582293514933712742998087893211978835026123137195361625100426479022506102533073738918354515113385171006637704784734277927461978016168542208 := by decide

private theorem node1 : Task 12799764998 triangles [] 9 0 := by
  apply zero_count 256272
  refine ⟨proper256272,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private def node2Entries : List WordLeaves.Entry := [(256272,1,13404317868132256582293514933712742998087893211978835026123137195361625100426479022506102533073738918354515113385171006637704784734277927461978016168542208),(256080,1,13404725443623080734303110244194319938840543070069093959900320160647815007077099667551500529738862248922194887028145920594495874550867864497525628755509248)]

private theorem node2 : Task 12799764998 triangles [] 9 1 := by
  refine WordLeaves.weighted node2Entries 53069729278120673683010243714004028704960788720073166367713324702896262746122135480372582063987445221888389870423225095192965571715404174213513215 ?_ ?_ gate_code 0 1 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node2Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      exact blocker256272
    ·
      exact blocker256080
  ·
    intro p hp
    simp only [node2Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper256272,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper256080,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · decide

private def node3Entries : List WordLeaves.Entry := [(256272,1,13404317868132256582293514933712742998087893211978835026123137195361625100426479022506102533073738918354515113385171006637704784734277927461978016168542208),(187920,1,13404329899351172301321274637812090602337191595471914280918889933159091392557310998248179652099601774697898345770394499037636227677797732840800122839236608),(256080,1,13404725443623080734303110244194319938840543070069093959900320160647815007077099667551500529738862248922194887028145920594495874550867864497525628755509248),(242832,1,13407794290839545512620239666324993120501128266462163193314500952779998224365474168564400713388905093968845016255620155518629111023651509457435739866267648)]

private theorem node3 : Task 12799764998 triangles [] 9 2 := by
  refine WordLeaves.weighted node3Entries 53069729278120673683010243714004028704960788720073166367713324702896262746122135480372582063987445221888389870423225095192965571715404174213513215 ?_ ?_ gate_code 1 (-3) (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node3Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    ·
      exact blocker256272
    ·
      exact blocker187920
    ·
      exact blocker256080
    ·
      exact blocker242832
  ·
    intro p hp
    simp only [node3Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    ·
      refine ⟨proper256272,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper187920,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper256080,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper242832,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · decide

theorem checked : Result 12799764998 (28-edgeCount 12799764998) := by
  have count : edgeCount 12799764998 = 19 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | 2 => exact node3
  | k+3 => omega

end W868.NineMasks.WordCore12799764998

#print axioms W868.NineMasks.WordCore12799764998.checked

namespace W868.NineMasks.WordBatches

theorem checked_349_350 (k : Fin 14664)
    (lower : 349 ≤ k.val) (upper : k.val < 350) :
    Result (W868.NineCatalogue.table9 k) (28-edgeCount (W868.NineCatalogue.table9 k)) := by
  have choices : k.val = 349 := by omega
  have exactIndex : k = ⟨349,by decide⟩ := Fin.ext choices
  subst k
  have entry : W868.NineCatalogue.table9 ⟨349,by decide⟩ = 12799764998 := by decide
  rw [entry]
  exact W868.NineMasks.WordCore12799764998.checked

end W868.NineMasks.WordBatches

#print axioms W868.NineMasks.WordBatches.checked_349_350
