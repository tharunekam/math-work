import W868Draft.RegistryWord

namespace W868.CriticalBlocks

open W868.SatProfiles

def tenShapes : List Four :=
  [(1,1,1,6),(1,1,2,5),(1,1,3,4),(1,2,2,4),(1,2,3,3),(2,2,2,3)]

/-- Only the first vertex of each class has a prescribed edge to the centre. -/
def weakMask (s : Four) (x y : Nat) : Option Bool :=
  let basic := prescribed (s,(1,1,1,1)) x y
  if x=0 ∨ y=0 then if basic=some true then some true else none else basic

private def markings (s : Four) : List Four :=
  let (a,b,c,d) := s
  (List.range a).flatMap fun i => (List.range b).flatMap fun j =>
  (List.range c).flatMap fun k => (List.range d).map fun l => (i+1,j+1,k+1,l+1)

private def cellOK (s b : Four) (x y : Fin 10) : Bool :=
  match weakMask s x y with
  | none => true
  | some v => decide (prescribed (s,b) x y = some v)

private def marksOK (s b : Four) : Bool :=
  (List.finRange 10).all fun x => (List.finRange 10).all (cellOK s b x)

private def shapeOK (s : Four) : Bool := (markings s).all (marksOK s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
private theorem shape1116 : shapeOK (1,1,1,6) = true := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
private theorem shape1125 : shapeOK (1,1,2,5) = true := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
private theorem shape1134 : shapeOK (1,1,3,4) = true := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
private theorem shape1224 : shapeOK (1,2,2,4) = true := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
private theorem shape1233 : shapeOK (1,2,3,3) = true := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
private theorem shape2223 : shapeOK (2,2,2,3) = true := by decide

private theorem weak_shape (p : Profile) (num : Numerics 10 p) :
    p.1 ∈ tenShapes ∧ ∀ (x y : Fin 10) (v : Bool), weakMask p.1 x y = some v →
      prescribed p x y = some v := by
  rcases p with ⟨⟨a,b,c,d⟩,i,j,k,l⟩
  obtain ⟨total,ab,bc,cd,ip,il,jp,jl,kp,kl,lp,ll⟩ := num
  have inside : (a,b,c,d) ∈ tenShapes := by
    simp only [tenShapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  have word : (i,j,k,l) ∈ markings (a,b,c,d) := by
    apply List.mem_flatMap.mpr
    refine ⟨i-1,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
    refine ⟨j-1,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
    refine ⟨k-1,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
    exact ⟨l-1,List.mem_range.mpr (by omega),by simp only [Prod.mk.injEq]; omega⟩
  have shape : shapeOK (a,b,c,d) = true := by
    simp only [tenShapes,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with e|e|e|e|e|e
    · rw [e]
      exact shape1116
    · rw [e]
      exact shape1125
    · rw [e]
      exact shape1134
    · rw [e]
      exact shape1224
    · rw [e]
      exact shape1233
    · rw [e]
      exact shape2223
  refine ⟨inside,?_⟩
  intro x y v h
  have mc := (List.all_eq_true.mp shape) (i,j,k,l) word
  have row := (List.all_eq_true.mp mc) x (List.mem_finRange x)
  have cell := (List.all_eq_true.mp row) y (List.mem_finRange y)
  change weakMask (a,b,c,d) x y = some v at h
  simpa [cellOK,h] using cell

/-- Six class-size templates suffice for any padded critical obstruction of
order ten. Each allows all unprescribed centre incidents to vary freely. -/
theorem weak_ten_numbering (G : SimpleGraph (Fin 10)) (v : Fin 10) (c : Fin 10 → Fin 4)
    (off : ∀ x y, x≠v → y≠v → G.Adj x y → c x≠c y)
    (seen : ∀ i : Fin 4, ∃ y, G.Adj v y ∧ c y=i) :
    ∃ (s : Four) (f : Fin 10 ≃ Fin 10), s ∈ tenShapes ∧
      ∀ (x y : Fin 10) (b : Bool), weakMask s x y = some b →
        (G.Adj (f x) (f y) ↔ b=true) := by
  obtain ⟨p,f,num,values⟩ := unrestricted_numbering G v c off seen
  have num' : Numerics 10 p := by simpa only [Fintype.card_fin] using num
  obtain ⟨shape,uses⟩ := weak_shape p num'
  let castIndex : Fin 10 ≃ Fin (Fintype.card (Fin 10)) := finCongr (Fintype.card_fin 10).symm
  refine ⟨p.1,castIndex.trans f,shape,?_⟩
  intro x y b h
  exact values (castIndex x) (castIndex y) b (uses x y b h)

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.weak_ten_numbering
