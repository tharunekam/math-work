prelude
import Init.Classical
import Init.Omega
import Init.Data.Nat.Lcm
import Init.Data.List.Perm

namespace PrivateDistance

/-- No two sites in this interval can have the same pair of residues. -/
theorem unique_double_class {lo width q p u v : Nat} (spacing : width ≤ Nat.lcm q p)
    (ulo : lo ≤ u) (uEnd : u < lo+width) (vlo : lo ≤ v) (vEnd : v < lo+width)
    (old : u%q = v%q) (new : u%p = v%p) : u=v := by
  have small {a b : Nat} (loA : lo ≤ a) (hiB : b < lo+width) (ab : a < b)
      (qeq : a%q=b%q) (peq : a%p=b%p) : False := by
    have d : Nat.lcm q p ∣ b-a := Nat.lcm_dvd
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq qeq.symm))
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq peq.symm))
    have := Nat.le_of_dvd (show 0<b-a by omega) d
    omega
  cases Nat.lt_or_ge u v with
  | inl less => exact False.elim (small ulo vEnd less old new)
  | inr ge =>
    cases Nat.eq_or_lt_of_le ge with
    | inl h => exact h.symm
    | inr less => exact False.elim (small vlo uEnd less old.symm new.symm)

/-- Each private site of a genuinely changed row needs its own other changed row whenever
    every relevant pair of moduli has least common multiple at least the interval width. -/
theorem changed_row_private_budget (allowed : Nat → Prop) (a b : Nat → Nat)
    (lo width q : Nat) (changed sites : List Nat)
    (at_q : a q%q ≠ b q%q) (outside : ∀ p, p ∉ changed → a p%p=b p%p)
    (distinct_sites : sites.Nodup)
    (bounds : ∀ u ∈ sites, lo≤u ∧ u<lo+width)
    (private_sites : ∀ u ∈ sites, u%q=a q%q ∧
      ∀ p, allowed p → u%p=a p%p → p=q)
    (new_cover : ∀ u ∈ sites, ∃ p, allowed p ∧ u%p=b p%p)
    (spacing : ∀ p ∈ changed, p ≠ q → width ≤ Nat.lcm q p) :
    sites.length ≤ (changed.erase q).length := by
  classical
  have hit (u : Nat) (hu : u ∈ sites) : ∃ p, p ∈ changed ∧ p ≠ q ∧ u%p=b p%p := by
    obtain ⟨p,allowedP,now⟩ := new_cover u hu
    obtain ⟨atq,unique⟩ := private_sites u hu
    have ne : p≠q := by
      intro eq
      subst p
      exact at_q (atq.symm.trans now)
    have used : p∈changed := by
      cases Classical.em (p∈changed) with
      | inl h => exact h
      | inr out => exact False.elim (ne (unique p allowedP (now.trans (outside p out).symm)))
    exact ⟨p,used,ne,now⟩
  let owner (u : Nat) := if hu : u∈sites then (hit u hu).choose else q
  have spec (u : Nat) (hu : u∈sites) :
      owner u∈changed ∧ owner u≠q ∧ u%(owner u)=b (owner u)%(owner u) := by
    simpa only [owner,dif_pos hu] using (hit u hu).choose_spec
  have nd : (sites.map owner).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct_sites.imp_of_mem
    intro u v hu hv ne same
    have su := spec u hu
    have sv := spec v hv
    have sameq := (private_sites u hu).1.trans (private_sites v hv).1.symm
    have samep : u%(owner u)=v%(owner u) := by
      rw [su.2.2,same,sv.2.2]
    exact ne (unique_double_class (spacing _ su.1 su.2.1)
      (bounds u hu).1 (bounds u hu).2 (bounds v hv).1 (bounds v hv).2 sameq samep)
  have sub : sites.map owner ⊆ changed.erase q := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    have h := spec u hu
    exact (List.mem_erase_of_ne h.2.1).mpr h.1
  simpa using nd.length_le_of_subset sub

end PrivateDistance
#print axioms PrivateDistance.unique_double_class
#print axioms PrivateDistance.changed_row_private_budget
