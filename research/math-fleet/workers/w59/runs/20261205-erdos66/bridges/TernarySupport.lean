import SparseRows
import Mathlib.Data.Nat.Log

/-! A concrete infinite set with logarithmic ordinary representation counts
away from the self-sums of two explicitly described base-four sets. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.BaseFour

/-- The natural numbers whose base-four digits are all zero or one. -/
inductive Thin : ℕ → Prop
  | zero : Thin 0
  | digit {a : ℕ} (ha : Thin a) (r : ℕ) (hr : r < 2) : Thin (4*a+r)

def U : Set ℕ := {a | Thin a}
def V : Set ℕ := (fun a : ℕ => 2*a) '' U
def shifts : Set ℕ := Set.range (fun k : ℕ => 4^k)
def S : Set ℕ := U ∪ pairSums V shifts

theorem thin_quarter {a : ℕ} (h : Thin a) : Thin (a/4) ∧ a%4 < 2 := by
  cases h with
  | zero => exact ⟨Thin.zero, by decide⟩
  | @digit n hn r hr =>
    have he : (4*n+r)/4 = n := by omega
    exact ⟨he.symm ▸ hn, by omega⟩

private theorem split_digits (n : ℕ) : ∃ a b, Thin a ∧ Thin b ∧ a+2*b=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0, 0, Thin.zero, Thin.zero, by omega⟩
    obtain ⟨a,b,ha,hb,hab⟩ := ih (n/4) (by omega)
    exact ⟨4*a+(n%2), 4*b+((n%4)/2), Thin.digit ha _ (by omega),
      Thin.digit hb _ (by omega), by omega⟩

private theorem unique_digits (n : ℕ) : ∀ {a b c d : ℕ},
    Thin a → Thin b → Thin c → Thin d → a+2*b=n → c+2*d=n → a=c ∧ b=d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c d ha hb hc hd hab hcd
    by_cases hz : n = 0
    · omega
    obtain ⟨ha', ha0⟩ := thin_quarter ha
    obtain ⟨hb', hb0⟩ := thin_quarter hb
    obtain ⟨hc', hc0⟩ := thin_quarter hc
    obtain ⟨hd', hd0⟩ := thin_quarter hd
    have h₁ : a/4 + 2*(b/4) = n/4 := by omega
    have h₂ : c/4 + 2*(d/4) = n/4 := by omega
    obtain ⟨he,hf⟩ := ih (n/4) (by omega) ha' hb' hc' hd' h₁ h₂
    omega

theorem cover (n : ℕ) : n ∈ pairSums U V := by
  obtain ⟨a,b,ha,hb,hn⟩ := split_digits n
  exact ⟨a,ha,2*b,⟨b,hb,rfl⟩,hn⟩

theorem direct : pairSumDirect U V := by
  rintro a _ c _ ha ⟨b,hb,rfl⟩ hc ⟨d,hd,rfl⟩ he
  obtain ⟨h₁,h₂⟩ := unique_digits (a+2*b) ha hb hc hd rfl he.symm
  exact ⟨h₁, congrArg (fun i : ℕ => 2*i) h₂⟩

theorem power_thin (k : ℕ) : Thin (4^k) := by
  induction k with
  | zero => exact Thin.digit Thin.zero 1 (by decide)
  | succ k ih =>
    simpa only [pow_succ, Nat.add_zero, Nat.mul_comm 4] using Thin.digit ih 0 (by decide)

theorem direct_shifts : pairSumDirect V shifts := by
  rintro v _ w _ hv ⟨i,rfl⟩ hw ⟨j,rfl⟩ he
  change v+4^i=w+4^j at he
  have h := direct (power_thin i) hv (power_thin j) hw (by omega : 4^i+v=4^j+w)
  exact ⟨h.2,h.1⟩

theorem zero_shift : pairSums U {0} = U := by
  ext a
  constructor
  · rintro ⟨v,hv,b,hb,he⟩
    have hb' : b=0 := hb
    subst b
    rw [Nat.add_zero] at he
    exact he ▸ hv
  · intro ha
    exact ⟨a,ha,0,rfl,Nat.add_zero _⟩

theorem shift_count {n : ℕ} (hn : 0 < n) :
    (((range (n+1)).product (range (n+1))).filter fun p =>
      p.1 ∈ ({0} : Set ℕ) ∧ p.2 ∈ shifts ∧ p.1+p.2 ≤ n).card = Nat.log 4 n + 1 := by
  classical
  let f : ℕ → ℕ × ℕ := fun k => (0,4^k)
  have hinj : Function.Injective f := by
    intro i j h
    have he := congrArg (fun p : ℕ × ℕ => Nat.log 4 p.2) h
    simpa only [f, Nat.log_pow (by decide : 1 < 4)] using he
  have eq : (((range (n+1)).product (range (n+1))).filter fun p =>
      p.1 ∈ ({0} : Set ℕ) ∧ p.2 ∈ shifts ∧ p.1+p.2 ≤ n) =
      (range (Nat.log 4 n + 1)).image f := by
    ext ⟨a,b⟩
    constructor
    · intro hp
      obtain ⟨_,ha,⟨i,hi⟩,hle⟩ := Finset.mem_filter.mp hp
      have ha' : a=0 := ha
      change 4^i=b at hi
      change a+b ≤ n at hle
      subst a
      subst b
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide : 1 < 4) (by omega))),rfl⟩
    · intro hp
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
      have hle : 4^i ≤ n := (Nat.le_log_iff_pow_le (by decide : 1 < 4) hn.ne').mp
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      change (0,4^i) = (a,b) at he
      obtain ⟨ha,hb⟩ := Prod.mk.inj he
      subst a
      subst b
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
        rfl, ⟨i,rfl⟩, by omega⟩
  rw [eq, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Keep the membership tests parametrized by sets as in the mixed-count lemma. -/
theorem shift_count_for (D E : Set ℕ) (hD : D={0}) (hE : E=shifts) {n : ℕ} (hn : 0<n) :
    (((range (n+1)).product (range (n+1))).filter fun p =>
      p.1 ∈ D ∧ p.2 ∈ E ∧ p.1+p.2 ≤ n).card = Nat.log 4 n+1 := by
  subst D
  subst E
  first
  | exact shift_count hn
  | rw [← shift_count hn]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter]

/-- Every positive row outside the two self-sum supports has an exact count. -/
theorem exact_off_self {n : ℕ} (hn : 0 < n)
    (hU : sumRep U n = 0) (hV : sumRep (pairSums V shifts) n = 0) :
    sumRep S n = 2*(Nat.log 4 n + 1) := by
  have hzero : pairSumDirect U {0} := by
    intro a b c d _ hb _ hd he
    have hb' : b=0 := hb
    have hd' : d=0 := hd
    exact ⟨by omega, by omega⟩
  have h := sumRep_off_self_of_complements U V {0} shifts n cover direct hzero direct_shifts
    (by simpa only [zero_shift] using hU) hV
  rw [shift_count_for {0} shifts rfl rfl hn, zero_shift] at h
  exact h

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.cover
#print axioms Erdos66Certificates.BaseFour.direct
#print axioms Erdos66Certificates.BaseFour.exact_off_self
