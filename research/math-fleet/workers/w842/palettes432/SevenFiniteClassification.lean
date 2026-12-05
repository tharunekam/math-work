import SevenFiniteFinish
import FamilyFixed

namespace EricksonSevenFinite
open EricksonXorArithmetic
open EricksonFamily

def ShiftWorks (c m h : Nat) : Prop := m-h ∈ bad ∧ c-h ∉ bad

private theorem failed_shift {c m h : Nat} (no : ¬ShiftWorks c m h) :
    (!bad.contains (m-h) || bad.contains (c-h)) = true := by
  by_cases ex : m-h ∈ bad
  · have avail : c-h ∈ bad := Classical.byContradiction (fun nx => no ⟨ex,nx⟩)
    simp [avail]
  · simp [ex]

theorem alternatives {c m : Nat} (hm : m∈forbidden) (lt : m<c) :
    (∃ w : Template, Fits w c m) ∨ ShiftWorks c m 1 ∨ ShiftWorks c m 2 := by
  by_cases one : ShiftWorks c m 1
  · exact Or.inr (Or.inl one)
  by_cases two : ShiftWorks c m 2
  · exact Or.inr (Or.inr two)
  have small : c<208 := by
    apply Classical.byContradiction
    intro large
    obtain ⟨j,ex,eq | eq⟩ := (shifted_iff m).mp hm
    · have miss : m-1 ∈ bad := by simpa [eq] using ex
      exact one ⟨miss,not_bad (from_206 _ (by omega))⟩
    · have miss : m-2 ∈ bad := by simpa [eq] using ex
      exact two ⟨miss,not_bad (from_206 _ (by omega))⟩
  apply Or.inl
  apply finite_residual small
  simp [required,hm,lt,failed_shift one,failed_shift two]

/-- A direct dispatcher for a graph realizability theorem over any predicate. -/
theorem dispatch {Q : Nat → Nat → Prop}
    (hom : ∀ {w : Template} {c m : Nat}, Fits w c m → Q c m)
    (shift : ∀ {c m h : Nat}, 4≤c → 3≤m → m<c → (h=1 ∨ h=2) →
      c-h∉bad → m-h∈bad → Q c m)
    {c m : Nat} (hm : m∈forbidden) (lt : m<c) : Q c m := by
  have minAll : (forbidden.all (fun j => decide (3≤j))) = true := by decide +kernel
  have low : 3≤m := of_decide_eq_true (List.all_eq_true.mp minAll m hm)
  obtain ⟨w,hw⟩ | ⟨gap,full⟩ | ⟨gap,full⟩ := alternatives hm lt
  · exact hom hw
  · exact shift (h:=1) (by omega) low lt (Or.inl rfl) full gap
  · exact shift (h:=2) (by omega) low lt (Or.inr rfl) full gap

/-- Small attainable internal palette three is realized by a rainbow triangle. -/
private theorem full_shift {c m h : Nat} (works : ShiftWorks c m h) (lt : m<c) :
    ∃ n : Nat, 0<n ∧ n≤2*c ∧ Spec n (c-h) ∧ ∀ q : Nat, ¬Spec q (m-h) := by
  obtain ⟨excluded,available⟩ := works
  by_cases positive : 4≤c-h
  · exact fixed_shift positive available excluded
  have hmin : (bad.all (fun j => decide (2≤j))) = true := by decide +kernel
  have mh : 2 ≤ m-h := of_decide_eq_true (List.all_eq_true.mp hmin (m-h) excluded)
  have eq : c-h=3 := by omega
  refine ⟨3,by decide,by omega,?_,?_⟩
  · simpa [eq,triangle] using spec_rainbow 3
  · intro q sq
    exact not_bad (k:=m-h) ⟨q,sq⟩ excluded

/-- Every one of the 77 palettes, for every greater c, has either an explicit
homogeneous template or a tagged XOR-block layout and an unattainable target. -/
theorem complete_alternatives {c m : Nat} (hm : m∈forbidden) (lt : m<c) :
    (∃ w : Template, Fits w c m) ∨
    ∃ h n : Nat, (h=1 ∨ h=2) ∧ 0<n ∧ n≤2*c ∧ Spec n (c-h) ∧ ∀ q : Nat, ¬Spec q (m-h) := by
  obtain hom | one | two := alternatives hm lt
  · exact Or.inl hom
  · obtain ⟨n,pos,room,spec,miss⟩ := full_shift one lt
    exact Or.inr ⟨1,n,Or.inl rfl,pos,room,spec,miss⟩
  · obtain ⟨n,pos,room,spec,miss⟩ := full_shift two lt
    exact Or.inr ⟨2,n,Or.inr rfl,pos,room,spec,miss⟩

#print axioms complete_alternatives
end EricksonSevenFinite
