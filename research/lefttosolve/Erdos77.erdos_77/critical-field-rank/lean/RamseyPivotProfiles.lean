module
prelude
public import Init.ByCases
public import RamseyUniversalityProduct
public import Init.Data.List.Perm
public import Init.Data.List.Sublist
public import Init.Classical

@[expose] public section

namespace Erdos77Universality

private theorem split_pivot_length {V : Type} (L : List V) (p : V → Bool) :
    (L.filter p).length+(L.filter fun x => !(p x)).length=L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => cases e : p x <;> simp [List.filter,e] <;> omega

/-- A class of pairwise external twins in a symmetric two-colouring is homogeneous. -/
theorem monochromatic_twins {V : Type} {R : V → V → Bool} (sym : ∀ x y,R x y=R y x)
    (T : List V) (uniq : T.Nodup)
    (twins : ∀ x∈T, ∀ y∈T, ∀ z∈T, z≠x → z≠y → R x z=R y z) :
    ∃ c, Mono R c T T := by
  cases T with
  | nil => exact ⟨false,uniq,fun _ h => h,.nil⟩
  | cons x L =>
    cases L with
    | nil => exact ⟨false,uniq,fun _ h => h,by simp⟩
    | cons y L =>
      have xy : x≠y := fun e => (List.nodup_cons.mp uniq).1 (by simp [e])
      have xmem : x∈x::y::L := by simp
      have ymem : y∈x::y::L := by simp
      have star (a : V) (ha : a∈x::y::L) (ax : a≠x) : R x a=R x y := by
        rw [sym x a,twins a ha y ymem x xmem (Ne.symm ax) xy,sym y x]
      refine ⟨R x y,uniq,fun _ h => h,?_⟩
      apply List.Pairwise.imp_of_mem (p:=uniq)
      intro a b ha hb ne
      by_cases bx : b=x
      · subst b
        exact (sym a x).trans (star a ha ne)
      · exact (twins a ha x xmem b hb (Ne.symm ne) bx).trans (star b hb bx)

/-- If every equal-signature class of rows contains at most k vertices,
d binary probes classify at most k times two to the d rows. -/
theorem binary_probe_count {V P : Type} (read : V → P → Bool) (pins : List P)
    (k : Nat) (S : List V)
    (small : ∀ T : List V, T.Sublist S → (∀ x∈T, ∀ y∈T, ∀ p∈pins, read x p=read y p) →
      T.length≤k) : S.length≤k*2^pins.length := by
  induction pins generalizing S with
  | nil =>
    simpa using small S (List.Sublist.refl S) (by simp)
  | cons p pins ih =>
    let split := fun c : Bool => S.filter fun x => read x p == c
    have side (c : Bool) : (split c).length≤k*2^pins.length := by
      apply ih
      intro T sub same
      apply small T (sub.trans List.filter_sublist)
      intro x hx y hy z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · have a := of_decide_eq_true (show decide (read x z=c)=true from (List.mem_filter.mp (sub.subset hx)).2)
        have b := of_decide_eq_true (show decide (read y z=c)=true from (List.mem_filter.mp (sub.subset hy)).2)
        exact a.trans b.symm
      · exact same x hx y hy z hz
    have h := split_pivot_length S (fun x => read x p)
    have a := side true
    have b := side false
    simp [split] at a b
    rw [List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    omega

/-- Binary pivot signatures off the pivot set force monochromatic twin
classes. This bound allows arbitrary behavior on all diagonal entries. -/
theorem determining_pivots_bound {V : Type} {R : V → V → Bool} (sym : ∀ x y,R x y=R y x)
    (S pins : List V) (k : Nat) (uniq : S.Nodup)
    (cap : ∀ c T, Mono R c S T → T.length≤k)
    (determines : ∀ x∈S, x∉pins → ∀ y∈S, y∉pins →
      (∀ p∈pins, R x p=R y p) → ∀ z∈S, z≠x → z≠y → R x z=R y z) :
    S.length≤pins.length+k*2^pins.length := by
  classical
  let inside := fun x => decide (x∈pins)
  let remaining := S.filter fun x => !(inside x)
  have pivotCount : (S.filter inside).length≤pins.length :=
    List.Nodup.length_le_of_subset (uniq.filter inside) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have rest : remaining.length≤k*2^pins.length := by
    apply binary_probe_count R pins
    intro T sub agree
    have support : T ⊆ S := fun _ h => (List.mem_filter.mp (sub.subset h)).1
    have notpin {x : V} (hx : x∈T) : x∉pins := by
      have h := (List.mem_filter.mp (sub.subset hx)).2
      simpa [inside] using h
    have unq : T.Nodup := (uniq.filter _).sublist sub
    obtain ⟨c,mon⟩ := monochromatic_twins sym T unq (fun x hx y hy z hz =>
      determines x (support hx) (notpin hx) y (support hy) (notpin hy) (agree x hx y hy) z (support hz))
    exact cap c T ⟨unq,support,mon.pairs⟩
  have total := split_pivot_length S inside
  change (S.filter (fun x => !(inside x))).length≤_ at rest
  omega

end Erdos77Universality

#print axioms Erdos77Universality.monochromatic_twins
#print axioms Erdos77Universality.binary_probe_count
#print axioms Erdos77Universality.determining_pivots_bound
