prelude
import PrivateDistance
import Init.Data.List.Count

namespace TwoArmCapacity

/-- Two same-parity survivors in an odd new class differ by an even multiple of its modulus. -/
theorem even_multiple_of_two_hits {q u v : Nat} (odd : q%2=1)
    (parity : u%2=v%2) (same : u%q=v%q) : ∃ m, v-u=q*(2*m) := by
  obtain ⟨k,h⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same.symm)
  have zero := Nat.sub_mod_eq_zero_of_mod_eq parity.symm
  rw [h,Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod] at zero
  obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero zero
  exact ⟨m,by rw [h,hm]⟩

private theorem one_class (xs : List Nat) (q a : Nat) (nd : xs.Nodup)
    (width : ∀ u ∈ xs, ∀ v ∈ xs, v-u<q) :
    xs.countP (fun u => decide (u%q=a%q)) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    have tail := ih nd.tail (fun u hu v hv => width u (List.mem_cons_of_mem _ hu)
      v (List.mem_cons_of_mem _ hv))
    cases Classical.em (t%q=a%q) with
    | inr nt => simpa [nt] using tail
    | inl ht =>
      have z : ts.countP (fun u => decide (u%q=a%q)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro u hu yes
        have hu' : u%q=a%q := of_decide_eq_true yes
        have ut : u≠t := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hu)
        have d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hu'.trans ht.symm))
        have e := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (ht.trans hu'.symm))
        have l := width t (List.mem_cons_self ..) u (List.mem_cons_of_mem _ hu)
        have r := width u (List.mem_cons_of_mem _ hu) t (List.mem_cons_self ..)
        cases Nat.lt_or_ge t u with
        | inl lt => have := Nat.le_of_dvd (show 0<u-t by omega) d; omega
        | inr ge => have := Nat.le_of_dvd (show 0<t-u by omega) e; omega
      simp [ht,z]

private theorem summed_charge (sites rows : List Nat) (b : Nat → Nat)
    (extra : Nat → Bool)
    (hit : ∀ u ∈ sites, ∃ p ∈ rows, u%p=b p%p)
    (cap : ∀ p ∈ rows, sites.countP (fun u => decide (u%p=b p%p)) ≤
      1+(if extra p then 1 else 0)) :
    sites.length ≤ rows.length+rows.countP extra := by
  induction rows generalizing sites with
  | nil =>
    cases sites with
    | nil => simp
    | cons u us => obtain ⟨p,hp,_⟩ := hit u (List.mem_cons_self ..); simp at hp
  | cons p ps ih =>
    let test := fun u : Nat => decide (u%p=b p%p)
    let rest := sites.filter (fun u => ¬test u)
    have sub : List.Sublist rest sites := List.filter_sublist
    have later (u : Nat) (hu : u∈rest) : ∃ j∈ps, u%j=b j%j := by
      obtain ⟨inside,miss⟩ := List.mem_filter.mp hu
      obtain ⟨j,hj,hits⟩ := hit u inside
      cases List.mem_cons.mp hj with
      | inl eq => subst j; simp [test,hits] at miss
      | inr mem => exact ⟨j,mem,hits⟩
    have right := ih rest later (fun j hj => Nat.le_trans sub.countP_le (cap j (List.mem_cons_of_mem _ hj)))
    have split := List.length_eq_countP_add_countP test (l := sites)
    have len : rest.length=sites.countP (fun u => ¬test u) := by
      simp only [rest,List.countP_eq_length_filter]
    have first := cap p (List.mem_cons_self ..)
    change sites.countP test ≤ _ at first
    simp only [List.length_cons, List.countP_cons]
    cases h : extra p <;> simp [h] at first ⊢ <;> omega

/-- Covering survivors on two short arms takes one row per site, apart from the
    rows permitting an even multiple in the band of cross-arm distances. -/
theorem survivor_count_le_rows_add_exceptional (left right rows : List Nat)
    (b : Nat → Nat) (exceptional : Nat → Bool) (low high : Nat)
    (ndL : left.Nodup) (ndR : right.Nodup)
    (cover : ∀ n ∈ left++right, ∃ q ∈ rows, n%q=b q%q)
    (odd : ∀ q∈rows, q%2=1)
    (same_parity : ∀ u∈left, ∀ v∈right, u%2=v%2)
    (band : ∀ u∈left, ∀ v∈right, low≤v-u ∧ v-u≤high)
    (widthL : ∀ q∈rows, ∀ u∈left, ∀ v∈left, v-u<q)
    (widthR : ∀ q∈rows, ∀ u∈right, ∀ v∈right, v-u<q)
    (detect : ∀ q∈rows, ∀ m, low≤q*(2*m) → q*(2*m)≤high → exceptional q=true) :
    left.length+right.length ≤ rows.length+rows.countP exceptional := by
  rw [← List.length_append]
  apply summed_charge _ _ b exceptional cover
  intro q hq
  let test := fun n : Nat => decide (n%q=b q%q)
  change (left++right).countP test ≤ _
  rw [List.countP_append]
  have l := one_class left q (b q) ndL (widthL q hq)
  have r := one_class right q (b q) ndR (widthR q hq)
  change left.countP test ≤ 1 at l
  change right.countP test ≤ 1 at r
  cases ee : exceptional q with
  | true => simp; omega
  | false =>
    simp
    cases Classical.em (left.countP test=0) with
    | inl h => omega
    | inr nz =>
      obtain ⟨u,hu,hitU⟩ := List.countP_pos_iff.mp (show 0<left.countP test by omega)
      have z : right.countP test=0 := by
        apply List.countP_eq_zero.mpr
        intro v hv hitV
        have ueq : u%q=b q%q := of_decide_eq_true hitU
        have veq : v%q=b q%q := of_decide_eq_true hitV
        obtain ⟨m,hm⟩ := even_multiple_of_two_hits (odd q hq) (same_parity u hu v hv) (ueq.trans veq.symm)
        have bounds := band u hu v hv
        rw [hm] at bounds
        have := detect q hq m bounds.1 bounds.2
        simp [ee] at this
      omega

end TwoArmCapacity
#print axioms TwoArmCapacity.even_multiple_of_two_hits
#print axioms TwoArmCapacity.survivor_count_le_rows_add_exceptional
