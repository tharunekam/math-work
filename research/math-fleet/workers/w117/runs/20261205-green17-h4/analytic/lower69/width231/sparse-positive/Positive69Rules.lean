import Four69Base

/-! Check a small list of admissible red positions by finite witnesses for every one of its subsets. -/
namespace Green17Positive69
open Green17Prefix204 Green17Prefix138 Green17Four69

def subsets : List Nat → List (Nat × List Nat)
  | [] => [(0,[])]
  | a::tail =>
    let rest := subsets tail
    rest.map (fun p => (2*p.1,p.2)) ++ rest.map (fun p => (2*p.1+1,a::p.2))

theorem filter_found (xs : List Nat) (f : Nat → Bool) :
    ∃ k : Nat, (k,xs.filter f)∈subsets xs := by
  induction xs with
  | nil => exact ⟨0,by simp [subsets]⟩
  | cons x xs ih =>
    obtain ⟨k,h⟩ := ih
    cases b : f x
    · refine ⟨2*k,?_⟩
      have stored : (2*k,xs.filter f)∈subsets (x::xs) :=
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(k,xs.filter f),h,rfl⟩))
      simpa [List.filter_cons,b] using stored
    · refine ⟨2*k+1,?_⟩
      have stored : (2*k+1,x::xs.filter f)∈subsets (x::xs) :=
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(k,xs.filter f),h,rfl⟩))
      simpa [List.filter_cons,b] using stored

abbrev obstruction (tag : Nat) (ys : List Nat) : Prop :=
  let a := (tag/2)%69
  let d := (tag/2)/69
  if tag%2=0 then 0<d ∧ a+2*d<69 ∧ a∈ys ∧ a+d∈ys ∧ a+2*d∈ys
  else 0<d ∧ a+16*d<69 ∧ ∀ j : Fin 17, a+j.val*d∉ys

def check (support : List Nat) (tape : Nat) : Bool :=
  (subsets support).all (fun p => decide (p.2.length≤4 ∨ obstruction ((tape >>> (13*p.1))%8192) p.2))

theorem cap_of_check (support : List Nat) (tape : Nat) (good : check support tape=true)
    (f : Nat → Bool) (free : Free f) (hit : Hit f)
    (cover : ∀ i : Nat, i<69 → f i=true → i∈support) : count f 0 69≤4 := by
  let ys := support.filter f
  obtain ⟨k,mem⟩ := filter_found support f
  have checked := of_decide_eq_true (List.all_eq_true.mp good (k,ys) mem)
  change ys.length≤4 ∨ obstruction ((tape >>> (13*k))%8192) ys at checked
  rcases checked with small|obstruct
  · let all := (List.range 69).filter f
    have subset : all⊆ys := by
      intro i h
      obtain ⟨inside,red⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨cover i (List.mem_range.mp inside) red,red⟩
    have nd : all.Nodup := List.nodup_range.filter _
    have size := nd.length_le_of_subset subset
    have eqn : count f 0 69=all.length := by simp [all,count_filter]
    omega
  · exfalso
    let tag := (tape >>> (13*k))%8192
    let a := (tag/2)%69
    let d := (tag/2)/69
    change (if tag%2=0 then 0<d ∧ a+2*d<69 ∧ a∈ys ∧ a+d∈ys ∧ a+2*d∈ys
      else 0<d ∧ a+16*d<69 ∧ ∀ j : Fin 17, a+j.val*d∉ys) at obstruct
    split at obstruct
    · obtain ⟨pos,inside,r0,r1,r2⟩ := obstruct
      exact free a d pos inside (List.mem_filter.mp r0).2
        (List.mem_filter.mp r1).2 (List.mem_filter.mp r2).2
    · obtain ⟨pos,inside,miss⟩ := obstruct
      obtain ⟨j,lt,red⟩ := hit a d pos inside
      have pro := Nat.mul_le_mul_right d (show j≤16 by omega)
      exact miss ⟨j,lt⟩ (List.mem_filter.mpr ⟨cover _ (by omega) red,red⟩)

#print axioms cap_of_check
end Green17Positive69
