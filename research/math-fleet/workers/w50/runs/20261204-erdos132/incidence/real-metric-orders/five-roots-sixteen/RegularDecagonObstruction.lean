module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section
namespace Erdos132.DecagonBisectorBank

private theorem covers {P : Finset ℝ} (hc : P.card ≤ 3) {a b c d : ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hc' : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    d = a ∨ d = b ∨ d = c := by
  classical
  have hs : ({a,b,c} : Finset ℝ) ⊆ P := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have sz : ({a,b,c} : Finset ℝ).card = 3 := by simp [hab, hac, hbc]
  have eq : ({a,b,c} : Finset ℝ) = P :=
    Finset.eq_of_subset_of_card_le hs (by omega)
  rw [← eq] at hd
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hd

private theorem sq_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a^2 < b^2 := by
  nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]

private theorem impossible_order {P : Finset ℝ} (few : P.card ≤ 3) {a b c d : ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (ab : a < b) (bc : b < c) (cd : c < d) : False := by
  rcases covers few ha hb hc hd ab.ne (ab.trans bc).ne bc.ne with e | e | e <;> linarith

/-- Squared distances seen within one F4 norm bank of the truncated or full decagon.
The two rational boxes contain cos(72°) and cos(36°), respectively. -/
theorem four_hues (P : Finset ℝ) {x k c : ℝ}
    (hx : 0 < x) (hsmall : x < 5/4) (hk : 0 < k)
    (hk2 : k^2 = 4*x*(1-c^2))
    (angles : (3/10 < c ∧ c < 8/25) ∨ (4/5 < c ∧ c < 41/50))
    (a : 2-2*c ∈ P) (b : 2+2*c ∈ P) (px : x ∈ P)
    (y : 1+x-k ∈ P) (z : 1+x+k ∈ P) : 4 ≤ P.card := by
  by_contra neg
  have few : P.card ≤ 3 := by omega
  have clo : 3/10 < c := by rcases angles with h | h <;> linarith [h.1]
  have cpos : 0 ≤ c := by linarith
  by_cases equal : x = 1+x-k
  · have ik : k = 1 := by linarith
    rcases angles with h | h
    · have sqh := sq_lt cpos h.2
      have p : 0 < x * (1/4 - c^2) := mul_pos hx (by nlinarith)
      have q : x < 1/3 := by rw [ik] at hk2; nlinarith
      exact impossible_order few px a z b (by linarith [h.2]) (by linarith) (by linarith)
    · have sql := sq_lt (by norm_num : (0:ℝ) ≤ 4/5) h.1
      have squ := sq_lt cpos h.2
      have p : 0 < x * (c^2 - 1/2) := mul_pos hx (by nlinarith)
      have q : 0 < x * (3/4 - c^2) := mul_pos hx (by nlinarith)
      have lower : 1/2 < x := by rw [ik] at hk2; nlinarith
      have upper : x < 1 := by rw [ik] at hk2; nlinarith
      exact impossible_order few a px z b (by linarith [h.1]) (by linarith) (by linarith [h.1])
  · have xz : x ≠ 1+x+k := by linarith
    have yz : 1+x-k ≠ 1+x+k := by linarith
    have ez : 2+2*c = 1+x+k := by
      rcases covers few px y z b equal xz yz with h | h | h <;> linarith
    rcases covers few px y z a equal xz yz with h | h | h
    · rcases angles with ang | ang
      · linarith [ang.2]
      · have kl : 2 < k := by linarith [ang.1]
        have sqk := sq_lt (by norm_num : (0:ℝ) ≤ 2) kl
        nlinarith [mul_nonneg hx.le (sq_nonneg c), ang.1]
    · have ux : x = 1 := by linarith
      have ek : k = 2*c := by linarith
      rw [ux, ek] at hk2
      rcases angles with ang | ang
      · nlinarith [sq_lt cpos ang.2]
      · nlinarith [sq_lt (by norm_num : (0:ℝ) ≤ 4/5) ang.1]
    · linarith

end Erdos132.DecagonBisectorBank

#print axioms Erdos132.DecagonBisectorBank.four_hues
