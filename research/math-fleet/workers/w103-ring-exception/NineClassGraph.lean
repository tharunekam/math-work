import Std

/-! The complete tripartite graph on F₃², colored by coordinate sum. -/
namespace Ramsey552.NineClassGraph

abbrev Class := Fin 3 × Fin 3

def color (x : Class) : Fin 3 := x.1+x.2

def Edge (x y : Class) : Prop := color x≠color y

private theorem cancel_left : ∀ a b c : Fin 3, a+b=a+c → b=c := by decide
private theorem cancel_right : ∀ a b c : Fin 3, b+a=c+a → b=c := by decide

private theorem third : ∀ a b c d : Fin 3, a≠b → a≠c → b≠c → a≠d → b≠d → c=d := by decide

/-- Within any fixed diagonal color, knowing either coordinate identifies a class. -/
theorem diagonal_left {x y : Class} (h : color x=color y) (e : x.1=y.1) : x=y := by
  apply Prod.ext e
  unfold color at h
  rw [e] at h
  exact cancel_left _ _ _ h

theorem diagonal_right {x y : Class} (h : color x=color y) (e : x.2=y.2) : x=y := by
  apply Prod.ext _ e
  unfold color at h
  rw [e] at h
  exact cancel_right _ _ _ h

/-- In every available rectangle of four distinct row/column pairs, one
field coordinate differs across both indices. -/
theorem corners {i j u v : Class} (ij : i≠j) (uv : u≠v)
    (iu : Edge i u) (ju : Edge j u) (iv : Edge i v) (jv : Edge j v) :
    (i.1≠j.1 ∧ u.1≠v.1) ∨ (i.2≠j.2 ∧ u.2≠v.2) := by
  by_cases row1:i.1=j.1
  · have diff : color i≠color j := fun h=>ij (diagonal_left h row1)
    have same := third _ _ _ _ diff iu ju iv jv
    exact Or.inr ⟨fun h=>ij (Prod.ext row1 h),fun e=>uv (diagonal_right same e)⟩
  by_cases row2:i.2=j.2
  · have diff : color i≠color j := fun h=>ij (diagonal_right h row2)
    have same := third _ _ _ _ diff iu ju iv jv
    exact Or.inl ⟨row1,fun e=>uv (diagonal_left same e)⟩
  by_cases col1:u.1=v.1
  · exact Or.inr ⟨row2,fun h=>uv (Prod.ext col1 h)⟩
  · exact Or.inl ⟨row1,col1⟩

/-- Select one of the other two diagonals and then its first coordinate. -/
def slot (c : Fin 3) (a : Fin 6) : Class :=
  let x:Fin 3:=⟨a.val%3,Nat.mod_lt _ (by decide)⟩
  let d:Fin 3:=c+(if a.val<3 then 1 else 2)
  (x,d-x)

theorem slot_injective : ∀ (c : Fin 3) (a b : Fin 6),slot c a=slot c b → a=b := by decide

private theorem available : ∀ (c : Fin 3) (x y : Fin 3),
    c≠color (x,y) ↔ ∃ a : Fin 6,slot c a=(x,y) := by decide

theorem slot_image (i j : Class) : Edge i j ↔ ∃ a : Fin 6,slot (color i) a=j :=
  available (color i) j.1 j.2

#print axioms diagonal_left
#print axioms diagonal_right
#print axioms corners
#print axioms slot_injective
#print axioms slot_image
end Ramsey552.NineClassGraph
