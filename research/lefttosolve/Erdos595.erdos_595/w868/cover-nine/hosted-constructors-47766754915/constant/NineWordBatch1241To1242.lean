module
prelude
public import W868Draft.NineMaskWordLeaves
public import W868Draft.NineCatalogueData

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


namespace W868.NineMasks.WordCore17045626528
open W868.NineMasks W868.NineMasks.Words W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,5,6),(0,5,7),(0,5,8),(1,4,6),(1,4,7),(1,4,8),(1,5,6),(1,5,7),(1,5,8),(2,3,6),(2,3,7),(2,3,8),(2,5,6),(2,5,7),(2,5,8),(3,4,6),(3,4,7),(3,4,8)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 17045626528 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gate_code : legalWord triangles = 205389204803255715873695659990284012981126478740206718874551020414909555840808420266611015341046769011684333597887841401107756005665478101225894313983 := by decide
private theorem proper259648 : Proper 17045626528 259648 := by decide
private theorem blocker259648 : blockWord 259648 = 13355024509487631702410688185757612018311488579833631293590144806045525031857559180391227773542839119679546426480548992817166585709855926118800244672036864 := by decide

private theorem node1 : Task 17045626528 triangles [] 4 0 := by
  apply zero_count 259648
  refine ⟨proper259648,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private theorem node2 : Task 17045626528 triangles [] 4 1 := by
  refine WordLeaves.constant 259648 13355024509487631702410688185757612018311488579833631293590144806045525031857559180391227773542839119679546426480548992817166585709855926118800244672036864 205389204803255715873695659990284012981126478740206718874551020414909555840808420266611015341046769011684333597887841401107756005665478101225894313983 ?_ blocker259648 gate_code ?_
  ·
    refine ⟨proper259648,?_⟩
    intro s hs
    exact False.elim (List.not_mem_nil hs)
  · decide

theorem checked : Result 17045626528 (28-edgeCount 17045626528) := by
  have count : edgeCount 17045626528 = 24 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | k+2 => omega

end W868.NineMasks.WordCore17045626528

#print axioms W868.NineMasks.WordCore17045626528.checked

namespace W868.NineMasks.WordBatches

theorem checked_1241_1242 (k : Fin 14664)
    (lower : 1241 ≤ k.val) (upper : k.val < 1242) :
    Result (W868.NineCatalogue.table9 k) (28-edgeCount (W868.NineCatalogue.table9 k)) := by
  have choices : k.val = 1241 := by omega
  have exactIndex : k = ⟨1241,by decide⟩ := Fin.ext choices
  subst k
  have entry : W868.NineCatalogue.table9 ⟨1241,by decide⟩ = 17045626528 := by decide
  rw [entry]
  exact W868.NineMasks.WordCore17045626528.checked

end W868.NineMasks.WordBatches

#print axioms W868.NineMasks.WordBatches.checked_1241_1242
