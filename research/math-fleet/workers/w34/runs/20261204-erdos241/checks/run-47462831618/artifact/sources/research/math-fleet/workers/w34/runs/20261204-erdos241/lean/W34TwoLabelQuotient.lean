import W34TwoLabelConstraint

/-! # Cardinal obstruction for odd-prime quotients of the two-label factor -/

open W34GroupSigned W34TwoLabelConstraint

namespace W34TwoLabelQuotient

variable {B C K : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
  [AddCommGroup C] [DecidableEq C] [Fintype C] [Field K]

theorem projected_mem_pair (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (hB3 : IsB3 (twoLabels x y)) (hS : signedSupport (twoLabels x y) = Finset.univ)
    (l : C →+ K) (hd : Function.Bijective (fun i : B => i+i))
    (hκ : ((2*((twoLabels x y).card:ℤ)-2:ℤ):K) ≠ 0) (h2 : (2:K) ≠ 0)
    {a : B × C} (ha : a ∈ twoLabels x y) :
    l a.2 = l (x 0) ∨ l a.2 = l (y 0) := by
  have h := projected_pair_eq_or_swap x y hxy hB3 hS l hd hκ h2 a.1 0
  rcases Finset.mem_union.mp ha with hx | hy
  · rw [(mem_labels_iff x a).mp hx]
    exact h.elim (fun q => Or.inl q.1) (fun q => Or.inr q.1)
  · rw [(mem_labels_iff y a).mp hy]
    exact h.elim (fun q => Or.inr q.2) (fun q => Or.inl q.2)

theorem signed_pair_cases (u v a b c : K) (ha : a=u ∨ a=v) (hb : b=u ∨ b=v)
    (hc : c=u ∨ c=v) :
    a+b-c=u ∨ a+b-c=v ∨ a+b-c=u+u-v ∨ a+b-c=v+v-u := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [add_comm]

theorem projected_card_le_four [Fintype K] (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (hB3 : IsB3 (twoLabels x y)) (hS : signedSupport (twoLabels x y) = Finset.univ)
    (l : C →+ K) (hl : Function.Surjective l) (hd : Function.Bijective (fun i : B => i+i))
    (hκ : ((2*((twoLabels x y).card:ℤ)-2:ℤ):K) ≠ 0) (h2 : (2:K) ≠ 0) :
    Fintype.card K ≤ 4 := by
  classical
  let u := l (x 0)
  let v := l (y 0)
  let S : Finset K := {u,v,u+u-v,v+v-u}
  have hsub : (Finset.univ : Finset K) ⊆ S := by
    intro z hz
    obtain ⟨w, hw⟩ := hl z
    have hmem : ((0:B),w) ∈ signedSupport (twoLabels x y) := by rw [hS]; simp
    obtain ⟨p, hp⟩ := mem_signedSupport.mp hmem
    obtain ⟨ha,hb,hc,hval⟩ := mem_tripleFiber.mp hp
    have hval' := congrArg (fun q : B × C => l q.2) hval
    change l (p.1.1.2+p.1.2.2-p.2.2)=l w at hval'
    rw [map_sub, map_add, hw] at hval'
    have hcand := signed_pair_cases u v _ _ _
      (projected_mem_pair x y hxy hB3 hS l hd hκ h2 ha)
      (projected_mem_pair x y hxy hB3 hS l hd hκ h2 hb)
      (projected_mem_pair x y hxy hB3 hS l hd hκ h2 hc)
    simpa only [S, Finset.mem_insert, Finset.mem_singleton, hval'] using hcand
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ] at hcard
  apply hcard.trans
  change (insert u (insert v (insert (u+u-v) ({v+v-u}:Finset K)))).card ≤ 4
  have h₀ := Finset.card_insert_le u (insert v (insert (u+u-v) ({v+v-u}:Finset K)))
  have h₁ := Finset.card_insert_le v (insert (u+u-v) ({v+v-u}:Finset K))
  have h₂ := Finset.card_insert_le (u+u-v) ({v+v-u}:Finset K)
  rw [Finset.card_singleton] at h₂
  omega

theorem coefficient_ne_zero (m : ℤ) (h2 : (2:K) ≠ 0)
    (hp : (m:K)^2-(m:K)+2=0) : ((2*m-2:ℤ):K) ≠ 0 := by
  intro h
  push_cast at h
  have hmul : (2:K)*((m:K)-1)=0 := by linear_combination h
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2)
  rw [hm] at hp
  exact h2 (by simpa using hp)

theorem no_root_mod_three : ∀ a : ZMod 3, a^2-a+2 ≠ 0 := by decide

theorem no_odd_prime_quotient (p : ℕ) [Fact p.Prime] (x y : B → C)
    (hxy : ∀ i, x i ≠ y i) (hB3 : IsB3 (twoLabels x y))
    (hS : signedSupport (twoLabels x y) = Finset.univ)
    (l : C →+ ZMod p) (hl : Function.Surjective l)
    (hd : Function.Bijective (fun i : B => i+i)) (h2 : (2:ZMod p) ≠ 0)
    (hpoly : ((twoLabels x y).card:ZMod p)^2-((twoLabels x y).card:ZMod p)+2=0) : False := by
  have hcast : (((twoLabels x y).card:ℤ):ZMod p)^2-(((twoLabels x y).card:ℤ):ZMod p)+2=0 := by
    exact_mod_cast hpoly
  have hκ := coefficient_ne_zero ((twoLabels x y).card:ℤ) h2 hcast
  have hp4 := projected_card_le_four x y hxy hB3 hS l hl hd hκ h2
  rw [ZMod.card] at hp4
  have hp : p.Prime := Fact.out
  have hpmin := hp.two_le
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h2 (by simpa using (ZMod.natCast_self 2))
  have hp4' : p ≠ 4 := by rintro rfl; norm_num at hp
  have hp3 : p=3 := by omega
  subst p
  exact no_root_mod_three _ hpoly

end W34TwoLabelQuotient
