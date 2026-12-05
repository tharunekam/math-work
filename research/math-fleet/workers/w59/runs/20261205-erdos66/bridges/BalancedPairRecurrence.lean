import TernaryWitness

/-! Scaling an arbitrary cutoff by four leaves all four choices of low
digits available. This gives exact counts at any fixed base-four fraction. -/

open Finset

namespace Erdos66Certificates.BaseFour

def pairBelow (m T : ℕ) : ℕ :=
  (((binaryWords m).product (binaryWords m)).filter fun z => z.1+z.2 < T).card

private def hits (T a b : ℕ) : ℕ := if a+b<T then 1 else 0

private theorem pairBelow_sum (m T : ℕ) :
    pairBelow m T = ∑ a ∈ binaryWords m, ∑ b ∈ binaryWords m, hits T a b := by
  simp only [pairBelow, Finset.card_filter, Finset.sum_product, hits]

private theorem sum_word_children (m : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ binaryWords (m+1), f a) = ∑ a ∈ binaryWords m, (f (4*a)+f (4*a+1)) := by
  have h₀ : Function.Injective (fun a : ℕ => 4*a) := by
    intro a b hab
    change 4*a=4*b at hab
    omega
  have h₁ : Function.Injective (fun a : ℕ => 4*a+1) := by
    intro a b hab
    change 4*a+1=4*b+1 at hab
    omega
  have hd : Disjoint ((binaryWords m).image fun a => 4*a)
      ((binaryWords m).image fun a => 4*a+1) := by
    apply Finset.disjoint_left.mpr
    intro n hz ho
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hz
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp ho
    change 4*a=n at ha
    change 4*b+1=n at hb
    omega
  rw [binaryWords, Finset.sum_union hd, Finset.sum_image h₀.injOn,
    Finset.sum_image h₁.injOn, Finset.sum_add_distrib]

private theorem child_slice (m T a r : ℕ) (hr : r < 2) :
    (∑ b ∈ binaryWords (m+1), hits (4*T) (4*a+r) b) =
      2*(∑ b ∈ binaryWords m, hits T a b) := by
  rw [sum_word_children, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change hits (4*T) (4*a+r) (4*b) + hits (4*T) (4*a+r) (4*b+1) = 2*hits T a b
  unfold hits
  split_ifs <;> omega

theorem pairBelow_scale (m T : ℕ) :
    pairBelow (m+1) (4*T) = 4*pairBelow m T := by
  rw [pairBelow_sum, pairBelow_sum, sum_word_children, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ b ∈ binaryWords (m+1), hits (4*T) (4*a) b) +
      (∑ b ∈ binaryWords (m+1), hits (4*T) (4*a+1) b) =
    4*(∑ b ∈ binaryWords m, hits T a b)
  have h₀ := child_slice m T a 0 (by decide)
  simp only [Nat.add_zero] at h₀
  rw [h₀, child_slice m T a 1 (by decide)]
  omega

/-- Ten of the sixteen pairs of two-digit words have sum below six. Their
four choices of low digits at each additional place preserve the count ratio. -/
theorem pairBelow_six (m : ℕ) :
    pairBelow (m+2) (6*4^m) = 10*4^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have step : 6*4^(m+1) = 4*(6*4^m) := by rw [pow_succ]; ring
    rw [step, pairBelow_scale, ih, pow_succ]
    ring

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.pairBelow_scale
#print axioms Erdos66Certificates.BaseFour.pairBelow_six
