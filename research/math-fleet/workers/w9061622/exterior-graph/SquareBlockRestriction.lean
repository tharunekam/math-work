module

public import CoreGram

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- The two neighbors of a position on its leave square. -/
def firstAcross (a : Fin 4) : Fin 4 := if a.val%2=0 then 1 else 0
def secondAcross (a : Fin 4) : Fin 4 := if a.val%2=0 then 3 else 2

theorem across_iff : ∀ a b : Fin 4,
    a.val%2≠b.val%2 ↔ b=firstAcross a ∨ b=secondAcross a := by decide

private theorem apart_across : ∀ a : Fin 4, firstAcross a≠secondAcross a := by decide

private theorem leave_value (F : Family p s q) (i : Fin p) (a : Fin 4) (z : Fin (4*p)) :
    coreLeave F (F.label i a) z =
      (if z=F.label i (firstAcross a) then 1 else 0) +
      (if z=F.label i (secondAcross a) then 1 else 0) := by
  have iff : coreLeave F (F.label i a) z=1 ↔
      z=F.label i (firstAcross a) ∨ z=F.label i (secondAcross a) := by
    rw [coreLeave_iff]
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨j,eq,opp⟩ := (F.leave i a (.inl z) (fun e => h (Sum.inl.inj e))).1 h'
      rcases (across_iff a j).1 opp with rfl | rfl
      · exact .inl (Sum.inl.inj eq)
      · exact .inr (Sum.inl.inj eq)
    · intro h
      have pos : ∃ j, z=F.label i j ∧ a.val%2≠j.val%2 := by
        rcases h with h|h
        · exact ⟨_,h,(across_iff _ _).2 (.inl rfl)⟩
        · exact ⟨_,h,(across_iff _ _).2 (.inr rfl)⟩
      obtain ⟨j,rfl,hopp⟩ := pos
      have diff : F.label i a≠F.label i j := fun e => hopp (congrArg (fun k : Fin 4 => k.val%2) (F.injective i e))
      exact ⟨diff,(F.leave i _ _ (fun e => diff (Sum.inl.inj e))).2 ⟨j,rfl,hopp⟩⟩
  have distinct : F.label i (firstAcross a)≠F.label i (secondAcross a) :=
    fun h => apart_across a (F.injective i h)
  by_cases h : z=F.label i (firstAcross a)
  · rw [iff.mpr (.inl h)]
    simp [h,distinct]
  · by_cases k : z=F.label i (secondAcross a)
    · rw [iff.mpr (.inr k)]
      simp [k,Ne.symm distinct]
    · have no := fun e => (iff.mp e).elim h k
      simp only [if_neg h,if_neg k,Nat.zero_add]
      unfold coreLeave at no ⊢
      split <;> grind

private theorem leave_symm (F : Family p s q) (a b : Fin (4*p)) :
    coreLeave F a b=coreLeave F b a := by
  have iff : coreLeave F a b=1 ↔ coreLeave F b a=1 := by
    rw [coreLeave_iff,coreLeave_iff]
    constructor <;> rintro ⟨ne,n⟩ <;> exact ⟨Ne.symm ne,fun ⟨z,h,k⟩ => n ⟨z,k,h⟩⟩
  unfold coreLeave at *
  split <;> split <;> grind

private theorem sum_at {n : Nat} (f : Fin n → Nat) (a : Fin n) :
    finiteSum (fun z => f z*(if z=a then 1 else 0))=f a := by
  calc
    _ = finiteSum (fun z => f a*(if z=a then 1 else 0)) := sum_congr (fun z => by by_cases h : z=a <;> simp [h])
    _ = _ := by rw [sum_scale,sum_delta,Nat.mul_one]

private theorem restrict_leave (F : Family p s q) (f : Fin (4*p) → Nat) (i : Fin p) (a : Fin 4) :
    finiteSum (fun z => f z*coreLeave F (F.label i a) z)=
    f (F.label i (firstAcross a))+f (F.label i (secondAcross a)) := by
  simp only [leave_value,Nat.mul_add,sum_add,sum_at]

/-- Original adjacency between two indexed leave squares. -/
def squareBlock (F : Family p s q) (i j : Fin p) (a b : Fin 4) : Bool :=
  F.adjacent (.inl (F.label i a)) (.inl (F.label j b))

/-- The componentwise intertwining identity holds for every pair of labelled
squares without any assumption on their internal edges. -/
theorem square_intertwines (F : Family p s q) (i j : Fin p) (a b : Fin 4) :
    (squareBlock F i j a (firstAcross b)).toNat + (squareBlock F i j a (secondAcross b)).toNat =
    (squareBlock F i j (firstAcross a) b).toNat + (squareBlock F i j (secondAcross a) b).toNat := by
  have eq := congrFun (congrFun (core_commutes_leave F) (F.label i a)) (F.label j b)
  dsimp [product] at eq
  rw [sum_congr (fun z => congrArg (fun k => coreAdj F (F.label i a) z * k) (leave_symm F z (F.label j b))),
      sum_congr (fun z => Nat.mul_comm (coreLeave F (F.label i a) z) (coreAdj F z (F.label j b))),
      restrict_leave,restrict_leave] at eq
  exact eq

/-- No original row can meet two vertices joined by a leave edge. -/
theorem square_row_parity (F : Family p s q) (i j : Fin p) (a b c : Fin 4)
    (h : squareBlock F i j a b=true) (k : squareBlock F i j a c=true) : b.val%2=c.val%2 := by
  apply Classical.byContradiction
  intro opp
  have ne : F.label j b≠F.label j c := fun e => opp (congrArg (fun t : Fin 4 => t.val%2) (F.injective j e))
  have no := (F.leave j b _ (fun e => ne (Sum.inl.inj e))).2 ⟨c,rfl,opp⟩
  exact no ⟨_,(F.symmetric _ _).trans h,(F.symmetric _ _).trans k⟩

#print axioms square_intertwines
#print axioms square_row_parity

end Erdos552.ExteriorGraph
