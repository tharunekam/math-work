module

public import SquareCrossBlocks
public import OddLeaveEdge

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

def tableFour (a b c d i : Fin 4) : Fin 4 :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

/-- The two alternating perfect matchings of a labelled four-cycle. -/
def alternate (other : Bool) : Fin 4 → Fin 4 :=
  if other then tableFour 3 2 1 0 else tableFour 1 0 3 2

private theorem match_enum : ∀ a b c d : Fin 4, let f := tableFour a b c d
    (∀ t, t.val%2≠(f t).val%2) → (∀ t, f (f t)=t) →
    ∃ other : Bool, ∀ t, f t=alternate other t := by dsimp only; decide

private theorem eta (f : Fin 4 → Fin 4) : tableFour (f 0) (f 1) (f 2) (f 3)=f := by
  funext t
  have idx : ∀ t : Fin 4, t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by decide
  rcases idx t with rfl|rfl|rfl|rfl <;> rfl

/-- If the common host degree is odd, the diagonal block consists precisely of
the two original edges of one alternating perfect matching on the leave square. -/
theorem square_internal_alternating (F : Family p s q) (even : q%2=0) (i : Fin p) :
    ∃ other : Bool, ∀ a b, squareBlock F i i a b=true ↔ alternate other a=b := by
  rcases square_block_dihedral F i i with empty|⟨f,_,h⟩
  · obtain ⟨b,_,edge⟩ := odd_incident_leave_edge F even i 0
    rw [empty] at edge
    contradiction
  · have opp (t) : t.val%2≠(f t).val%2 := by
      obtain ⟨b,par,edge⟩ := odd_incident_leave_edge F even i t
      rwa [(h t b).mp edge]
    have invol (t) : f (f t)=t := by
      apply (h _ _).mp
      exact (F.symmetric _ _).trans ((h t _).mpr rfl)
    have classify := match_enum (f 0) (f 1) (f 2) (f 3)
    dsimp only at classify
    rw [eta] at classify
    obtain ⟨other,m⟩ := classify opp invol
    exact ⟨other,fun a b => by rw [←m]; exact h a b⟩

def Joined (F : Family p s q) (i j : Fin p) : Prop :=
  i≠j ∧ ∃ a b, squareBlock F i j a b=true

noncomputable def quotientAdj (F : Family p s q) (i j : Fin p) : Nat := by
  classical exact if Joined F i j then 1 else 0

theorem joined_symmetric (F : Family p s q) {i j : Fin p} :
    Joined F i j ↔ Joined F j i := by
  constructor <;> rintro ⟨diff,a,b,e⟩ <;> exact ⟨Ne.symm diff,b,a,(F.symmetric _ _).trans e⟩

theorem quotient_simple (F : Family p s q) :
    (∀ i, quotientAdj F i i=0) ∧ (∀ i j, quotientAdj F i j=quotientAdj F j i) ∧
    (∀ i j, quotientAdj F i j=0 ∨ quotientAdj F i j=1) := by
  classical
  refine ⟨fun i => by simp [quotientAdj,Joined],fun i j => ?_,fun i j => ?_⟩
  · unfold quotientAdj
    rw [joined_symmetric F (i:=i) (j:=j)]
  · unfold quotientAdj
    split <;> simp

private theorem sum_one_bit (f : Fin 4 → Bool) (x : Fin 4)
    (e : ∀ b, f b=true ↔ x=b) : finiteSum (fun b => (f b).toNat)=1 := by
  rw [sum_congr (g:=fun b => if b=x then 1 else 0) (fun b => ?_),sum_delta]
  by_cases eq : b=x
  · subst b
    simp [(e x).mpr rfl]
  · have n : f b=false := Bool.eq_false_iff.mpr (fun h => eq ((e b).mp h).symm)
    simp [eq,n]

/-- Every vertex of a component sees one original neighbor in each adjacent
quotient component, one in its own component, and zero in all other components. -/
theorem square_row_count (F : Family p s q) (even : q%2=0) (i j : Fin p) (a : Fin 4) :
    finiteSum (fun b => (squareBlock F i j a b).toNat)=
      (if j=i then 1 else 0)+quotientAdj F i j := by
  classical
  by_cases eq : j=i
  · subst j
    obtain ⟨b,e⟩ := square_internal_alternating F even i
    rw [sum_one_bit _ _ (e a)]
    simp [(quotient_simple F).1]
  · have diff := Ne.symm eq
    rcases square_block_dihedral F i j with empty|⟨f,_,e⟩
    · have no : ¬Joined F i j := by rintro ⟨_,x,y,h⟩; rw [empty] at h; contradiction
      simp [empty,sum_const,quotientAdj,no,eq]
    · have yes : Joined F i j := ⟨diff,a,f a,(e _ _).mpr rfl⟩
      rw [sum_one_bit _ _ (e a)]
      simp [quotientAdj,yes,eq]

#print axioms square_internal_alternating
#print axioms quotient_simple
#print axioms square_row_count

end Erdos552.ExteriorGraph
