import Mathlib

namespace Erdos25MovingCenter

def Deleted (D : Set ℕ) (r : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ q ∈ D, 0 < q ∧ q ≤ n ∧ Nat.ModEq q n (r q)

def Multiple (D : Set ℕ) (n : ℕ) : Prop :=
  ∃ q ∈ D, 0 < q ∧ q ∣ n

def Minimal (D : Set ℕ) (p : ℕ) : Prop :=
  p ∈ D ∧ 0 < p ∧ ∀ d ∈ D, 0 < d → d ∣ p → d = p

theorem minimal_primitive {D : Set ℕ} {p q : ℕ} (hp : Minimal D p)
    (hq : Minimal D q) (hd : p ∣ q) : p = q :=
  hq.2.2 p hp.1 hp.2.1 hd

theorem positive_center {D : Set ℕ} {r : ℕ → ℕ} {s n X : ℕ}
    (phase : ∀ q ∈ D, 0 < q → q ≤ X → Nat.ModEq q (r q) s)
    (hs : s < n) (hn : n ≤ X) :
    Deleted D r n ↔ Multiple D (n-s) := by
  have eq : n-s+s = n := Nat.sub_add_cancel hs.le
  constructor
  · rintro ⟨q,hq,hp,ha,hm⟩
    refine ⟨q,hq,hp,Nat.modEq_zero_iff_dvd.mp ?_⟩
    apply Nat.ModEq.add_right_cancel' s
    simpa only [eq, Nat.zero_add] using hm.trans (phase q hq hp (ha.trans hn))
  · rintro ⟨q,hq,hp,hd⟩
    have qt := Nat.le_of_dvd (show 0 < n-s by omega) hd
    have qn : q ≤ n := by omega
    refine ⟨q,hq,hp,qn,?_⟩
    have h := (Nat.modEq_zero_iff_dvd.mpr hd).add_right s
    rw [eq, Nat.zero_add] at h
    exact h.trans (phase q hq hp (qn.trans hn)).symm

theorem negative_center {D : Set ℕ} {r : ℕ → ℕ} {s n X : ℕ}
    (phase : ∀ q ∈ D, 0 < q → q ≤ X → q ∣ r q + s)
    (hs : s < n) (hn : n ≤ X) :
    (Deleted D r n → Multiple D (n+s)) ∧
    (Multiple D (n+s) → ¬Deleted D r n → Minimal D (n+s)) := by
  have activate {q : ℕ} (hq : q ∈ D) (hp : 0 < q) (ha : q ≤ n) (hd : q ∣ n+s) :
      Deleted D r n := by
    refine ⟨q,hq,hp,ha,Nat.ModEq.add_right_cancel' s ?_⟩
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (phase q hq hp (ha.trans hn))).symm
  have small {q : ℕ} (hd : q ∣ n+s) (hne : q ≠ n+s) : q ≤ n := by
    obtain ⟨k,hk⟩ := hd
    have hk2 : 2 ≤ k := by
      by_contra ht
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [Nat.mul_zero] at hk
        omega
      · rw [Nat.mul_one] at hk
        omega
    have h := Nat.mul_le_mul_left q hk2
    omega
  constructor
  · rintro ⟨q,hq,hp,ha,hm⟩
    refine ⟨q,hq,hp,Nat.modEq_zero_iff_dvd.mp ?_⟩
    exact (hm.add_right s).trans (Nat.modEq_zero_iff_dvd.mpr (phase q hq hp (ha.trans hn)))
  · rintro ⟨q,hq,hp,hd⟩ hnone
    have same : q = n+s := by
      by_contra h
      exact hnone (activate hq hp (small hd h) hd)
    refine ⟨same ▸ hq,by omega,?_⟩
    intro d hD hp' hd'
    by_contra h
    exact hnone (activate hD hp' (small hd' h) hd')

end Erdos25MovingCenter

#print axioms Erdos25MovingCenter.positive_center
#print axioms Erdos25MovingCenter.negative_center
