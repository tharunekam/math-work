import Init.Data.Nat.Coprime
import Support53791Catalogue
import Catalogue53791Exclusion

namespace Erdos1052.Catalogue53791

open Erdos1052.Support53791.Catalogue

set_option maxRecDepth 10000

private noncomputable def separated (q : Nat) : Bool :=
  primes.all fun x => decide (x = q ∨ Nat.Coprime q x)

private theorem coprime_product {q : Nat} {xs : List Nat}
    (h : ∀ x ∈ xs, Nat.Coprime q x) : Nat.Coprime q xs.prod := by
  induction xs with
  | nil => exact Nat.coprime_one_right q
  | cons x xs ih =>
    exact (h x (by simp)).mul_right (ih (fun y hy => h y (by simp [hy])))

private def local_checks (p q : Nat) : Prop :=
  p ≤ cutoff ∧ p ∉ baseline ∧ 1 < q ∧ q ∣ p+1 ∧ Nat.Coprime q 2 ∧ Nat.Coprime q 41

private instance (p q : Nat) : Decidable (local_checks p q) := by
  unfold local_checks
  infer_instance

private theorem parent_forces_child {P : Nat → Prop} (law : SuccessorLaw P)
    {p q : Nat} (check : local_checks p q) (other : separated q = true) (hp : P p) : P q := by
  obtain ⟨bound, ordinary, large, divides, two, fortyone⟩ := check
  rcases law p hp bound with hb | ⟨_, _, a, b, parts, _, _, smaller, eq⟩
  · exact False.elim (ordinary hb)
  · apply Classical.byContradiction
    intro absent
    have cop : ∀ x ∈ parts, Nat.Coprime q x := by
      intro x hx
      obtain ⟨_, xp, present⟩ := smaller x hx
      have hxcat := covers law x present (Nat.le_trans (Nat.le_of_lt xp) bound)
      have val := of_decide_eq_true (List.all_eq_true.mp other x hxcat)
      rcases val with xx | yes
      · exact False.elim (absent (xx ▸ present))
      · exact yes
    have hwhole := ((two.pow_right a).mul_right (fortyone.pow_right b)).mul_right (coprime_product cop)
    have hone := hwhole.eq_one_of_dvd (eq ▸ divides)
    omega

private theorem separate41983 : separated 41983 = true := by decide +kernel
private theorem separate27540847 : separated 27540847 = true := by decide +kernel
private theorem separate90912339247 : separated 90912339247 = true := by decide +kernel
private theorem separate71771447281 : separated 71771447281 = true := by decide +kernel

/-- Under the original smaller-prime law and absence of 41983, every occurring
ordinary prime at most one trillion belongs to the explicit 290-element list. -/
theorem catalogue_290_of_successor_law {P : Nat → Prop} (law : SuccessorLaw P)
    (missing : ¬ P 41983) (p : Nat) (hp : P p) (small : p ≤ 10^12) : p ∈ kept := by
  have same : primes = candidates := by decide +kernel
  have pc : p ∈ candidates := same ▸ covers law p hp small
  apply List.mem_filter.mpr
  refine ⟨pc, ?_⟩
  have not_forbidden : p ∉ forbidden := by
    intro hh
    have h27540847 : ¬ P 27540847 := fun h => missing (parent_forces_child law (p := 27540847) (q := 41983) (by decide +kernel) separate41983 h)
    have h4434496357 : ¬ P 4434496357 := fun h => missing (parent_forces_child law (p := 4434496357) (q := 41983) (by decide +kernel) separate41983 h)
    have h7050457087 : ¬ P 7050457087 := fun h => missing (parent_forces_child law (p := 7050457087) (q := 41983) (by decide +kernel) separate41983 h)
    have h90912339247 : ¬ P 90912339247 := fun h => missing (parent_forces_child law (p := 90912339247) (q := 41983) (by decide +kernel) separate41983 h)
    have h112807313407 : ¬ P 112807313407 := fun h => missing (parent_forces_child law (p := 112807313407) (q := 41983) (by decide +kernel) separate41983 h)
    have h181824342631 : ¬ P 181824342631 := fun h => missing (parent_forces_child law (p := 181824342631) (q := 41983) (by decide +kernel) separate41983 h)
    have h224065622047 : ¬ P 224065622047 := fun h => missing (parent_forces_child law (p := 224065622047) (q := 41983) (by decide +kernel) separate41983 h)
    have h363649356991 : ¬ P 363649356991 := fun h => missing (parent_forces_child law (p := 363649356991) (q := 41983) (by decide +kernel) separate41983 h)
    have h574171599103 : ¬ P 574171599103 := fun h => missing (parent_forces_child law (p := 574171599103) (q := 41983) (by decide +kernel) separate41983 h)
    have h704356515871 : ¬ P 704356515871 := fun h => missing (parent_forces_child law (p := 704356515871) (q := 41983) (by decide +kernel) separate41983 h)
    have h71771447281 : ¬ P 71771447281 := fun h => h27540847 (parent_forces_child law (p := 71771447281) (q := 27540847) (by decide +kernel) separate27540847 h)
    have h181824678493 : ¬ P 181824678493 := fun h => h90912339247 (parent_forces_child law (p := 181824678493) (q := 90912339247) (by decide +kernel) separate90912339247 h)
    have h225614618623 : ¬ P 225614618623 := fun h => h27540847 (parent_forces_child law (p := 225614618623) (q := 27540847) (by decide +kernel) separate27540847 h)
    have h574171578247 : ¬ P 574171578247 := fun h => h71771447281 (parent_forces_child law (p := 574171578247) (q := 71771447281) (by decide +kernel) separate71771447281 h)
    simp only [forbidden, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  simpa using not_forbidden

#print axioms catalogue_290_of_successor_law
end Erdos1052.Catalogue53791
