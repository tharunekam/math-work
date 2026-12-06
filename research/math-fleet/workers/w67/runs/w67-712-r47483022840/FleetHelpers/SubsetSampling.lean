import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FleetHelpers.SubsetSampling
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def inside (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) := H.filter (·⊆S)

theorem incidence (H : Finset (Finset V)) (k m : ℕ) (km : k≤m) (uniform : ∀ e∈H,e.card=k) :
    (∑ S∈univ.powersetCard m,(inside H S).card)=H.card*(Fintype.card V-k).choose (m-k) := by
  classical
  let U := (univ : Finset V).powersetCard m
  have row (S : Finset V) : (inside H S).card=∑ e∈H,if e⊆S then 1 else 0 := by
    simp [inside]
  have col (e : Finset V) (he : e∈H) : (∑ S∈U,if e⊆S then 1 else 0)=
      (Fintype.card V-k).choose (m-k) := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    dsimp [U]
    rw [card_filter_powersetCard_subset e univ m (subset_univ e) (by simpa only [uniform e he] using km),
      card_univ,uniform e he]
  change (∑ S∈U,(inside H S).card)=_
  simp only [row]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ H,(Fintype.card V-k).choose (m-k) := sum_congr rfl col
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype V] in
theorem local_cap (H : Finset (Finset V)) (k : ℕ) (uniform : ∀ e∈H,e.card=k) (S : Finset V) :
    (inside H S).card≤S.card.choose k := by
  rw [← card_powersetCard]
  apply card_le_card
  intro e he
  exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2,uniform e (mem_filter.mp he).1⟩

/-- Sample m actual vertices. Each exceptional four-set contributes
to precisely (n-4 choose m-4) samples. -/
theorem count (H Q : Finset (Finset V)) (m cap : ℕ) (hm : 4≤m)
    (triples : ∀ e∈H,e.card=3) (quads : ∀ e∈Q,e.card=4)
    (clean : ∀ S : Finset V,S.card=m → (inside Q S).card=0 → (inside H S).card≤cap) :
    H.card*(Fintype.card V-3).choose (m-3) ≤
      (Fintype.card V).choose m*cap+
      m.choose 3*(Q.card*(Fintype.card V-4).choose (m-4)) := by
  classical
  let U := (univ : Finset V).powersetCard m
  have row (S : Finset V) (h : S∈U) : (inside H S).card≤cap+m.choose 3*(inside Q S).card := by
    have sm := (mem_powersetCard.mp h).2
    by_cases zero : (inside Q S).card=0
    · simpa only [zero,mul_zero,add_zero] using clean S sm zero
    · have max := local_cap H 3 triples S
      rw [sm] at max
      have one : 1≤(inside Q S).card := by omega
      have v := Nat.mul_le_mul_left (m.choose 3) one
      omega
  have total := sum_le_sum row
  change (∑ S∈univ.powersetCard m,(inside H S).card) ≤
      ∑ S∈univ.powersetCard m,(cap+m.choose 3*(inside Q S).card) at total
  rw [incidence H 3 m (by omega) triples,sum_add_distrib,← mul_sum,
    incidence Q 4 m hm quads] at total
  simpa only [sum_const,card_powersetCard,card_univ,nsmul_eq_mul] using total

theorem normalize (n m e b cap : ℕ) (hm : 4≤m) (hn : m≤n)
    (bound : e*(n-3).choose (m-3)≤n.choose m*cap+m.choose 3*(b*(n-4).choose (m-4))) :
    (e:ℝ)/n.choose 3≤(cap:ℝ)/m.choose 3 + (m.choose 4:ℝ)*b/n.choose 4 := by
  have a : 0<(n.choose 3:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3≤n)
  have v : 0<(n.choose 4:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 4≤n)
  have c : 0<(n.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have u : 0<(m.choose 3:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3≤m)
  have p3 : (n.choose m:ℝ)*m.choose 3=(n.choose 3:ℝ)*(n-3).choose (m-3) := by
    exact_mod_cast (Nat.choose_mul (n:=n) (k:=m) (s:=3) (by omega))
  have p4 : (n.choose m:ℝ)*m.choose 4=(n.choose 4:ℝ)*(n-4).choose (m-4) := by
    exact_mod_cast (Nat.choose_mul (n:=n) (k:=m) (s:=4) hm)
  have h : (e:ℝ)*(n-3).choose (m-3)≤(n.choose m:ℝ)*cap+
      (m.choose 3:ℝ)*(b*(n-4).choose (m-4)) := by exact_mod_cast bound
  have left : (e:ℝ)/n.choose 3=((e:ℝ)*(n-3).choose (m-3))/((n.choose m:ℝ)*m.choose 3) := by
    rw [p3]
    have y : 0<((n-3).choose (m-3):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m-3≤n-3)
    field_simp
  rw [left]
  apply (div_le_iff₀ (mul_pos c u)).mpr
  calc
    _ ≤ _ := h
    _ = _ := by
      have z := congrArg (fun x : ℝ=>(m.choose 3:ℝ)*b*x) p4
      field_simp [v.ne',u.ne']
      linarith only [z]

#print axioms incidence
#print axioms count
#print axioms normalize
end FleetHelpers.SubsetSampling
