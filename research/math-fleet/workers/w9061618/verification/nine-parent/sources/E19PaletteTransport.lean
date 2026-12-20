import E19Unordered
import E19PaletteJoin

namespace E19PaletteTransport
open E19Unordered

def Missing (w : Nat) (rows : List Nat) : Prop :=
  ∃ i < w, ∀ m ∈ rows, m.testBit i = false

def Colorable (k : Nat) (rows : List Nat) : Prop :=
  ∃ c : Nat → Fin k, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n

/-- A smaller-support witness pulls back to a smaller-support witness on the original sites. -/
theorem missing_of_equivalent {w : Nat} {left right : List Nat}
    (h : Equivalent w left right) (small : Missing w right) : Missing w left := by
  obtain ⟨f,g,_,fg,fix,forward,_⟩ := h
  obtain ⟨i,hi,miss⟩ := small
  have low : g i < w := by
    apply Nat.lt_of_not_ge
    intro high
    have eq : g i = i := (fix (g i) high).symm.trans (fg i)
    omega
  refine ⟨g i,low,?_⟩
  intro m hm
  obtain ⟨n,hn,agree⟩ := forward m hm
  calc
    m.testBit (g i) = n.testBit (f (g i)) := agree (g i)
    _ = n.testBit i := by rw [fg]
    _ = false := miss n hn

/-- The intersection graph coloring transfers for every palette size and every site width. -/
theorem coloring_of_equivalent {w k : Nat} {left right : List Nat}
    (h : Equivalent w left right) (colored : Colorable k right) : Colorable k left := by
  classical
  obtain ⟨f,_,_,_,_,forward,_⟩ := h
  obtain ⟨c,proper⟩ := colored
  let repr (m : Nat) := if hm : m ∈ left then Classical.choose (forward m hm) else 0
  have spec (m : Nat) (hm : m ∈ left) :
      repr m ∈ right ∧ sameIncidence f m (repr m) := by
    dsimp only [repr]
    rw [dif_pos hm]
    exact Classical.choose_spec (forward m hm)
  refine ⟨fun m => c (repr m),?_⟩
  intro m hm n hn different intersect
  have a := spec m hm
  have b := spec n hn
  have distinct : repr m ≠ repr n := by
    intro eq
    apply different
    apply Nat.eq_of_testBit_eq
    intro x
    exact (a.2 x).trans ((congrArg (fun q : Nat => q.testBit (f x)) eq).trans (b.2 x).symm)
  have overlap : repr m &&& repr n ≠ 0 := by
    intro disjoint
    apply intersect
    apply Nat.eq_of_testBit_eq
    intro x
    have atSite := congrArg (fun q : Nat => q.testBit (f x)) disjoint
    change (repr m &&& repr n).testBit (f x) = (0 : Nat).testBit (f x) at atSite
    simp only [Nat.testBit_and,Nat.zero_testBit] at atSite ⊢
    rw [a.2 x,b.2 x]
    exact atSite
  exact proper (repr m) a.1 (repr n) b.1 distinct overlap

/-- Equality of the underlying unordered row lists uses the identity site permutation. -/
theorem equivalent_of_perm {w : Nat} {a b : List Nat} (p : a.Perm b) : Equivalent w a b := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro m hm
    exact ⟨m,p.mem_iff.mp hm,fun _ => rfl⟩
  · intro m hm
    exact ⟨m,p.mem_iff.mpr hm,fun _ => rfl⟩

/-- The third branch carries the original checked packed table and the literal
site isomorphism consumed by the Fin 13 coloring theorem. -/
def Classified (rows : List Nat) : Prop :=
  Missing 12 rows ∨ Colorable 5 rows ∨
    ∃ target code, Equivalent 12 rows target ∧ E19Packed.good 13 (target, code) = true

theorem classify {left right : List Nat} (h : Equivalent 12 left right)
    (verified : E19PaletteDecision.Covered right) : Classified left := by
  rcases verified with small | five | ⟨target,code,perm,check⟩
  · exact Or.inl (missing_of_equivalent h small)
  · exact Or.inr (Or.inl (coloring_of_equivalent h five))
  · exact Or.inr (Or.inr ⟨target,code,E19Unordered.trans h (equivalent_of_perm perm),check⟩)

theorem classify_from_catalog {rows : List Nat} {catalog : List (List Nat)}
    (verified : E19PaletteJoin.CoveredList catalog)
    (represented : ∃ model ∈ catalog, Equivalent 12 rows model) : Classified rows := by
  obtain ⟨model,hm,equiv⟩ := represented
  exact classify equiv (verified model hm)

end E19PaletteTransport
#print axioms E19PaletteTransport.missing_of_equivalent
#print axioms E19PaletteTransport.coloring_of_equivalent
#print axioms E19PaletteTransport.equivalent_of_perm
#print axioms E19PaletteTransport.classify
#print axioms E19PaletteTransport.classify_from_catalog
