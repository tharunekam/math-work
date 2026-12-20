import Mathlib

namespace Erdos552.MultiplierSidon

/-- Transport injectivity of nonzero ordered differences through an additive embedding. -/
theorem transport {K V : Type*} [AddGroup K] [AddGroup V]
    (M : Set K) (D : Set V) (f : K → V)
    (hf : Function.Injective f)
    (hsub : ∀ a b : K, f (a-b) = f a - f b)
    (hm : ∀ a ∈ M, f a ∈ D)
    (hs : ∀ a b c d : V, a ∈ D → b ∈ D → c ∈ D → d ∈ D →
      a ≠ b → c ≠ d → a-b = c-d → a=c ∧ b=d)
    (a b c d : K) (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M)
    (hab : a ≠ b) (hcd : c ≠ d) (he : a-b = c-d) : a=c ∧ b=d := by
  have he' : f a - f b = f c - f d := by
    calc
      f a - f b = f (a-b) := (hsub a b).symm
      _ = f (c-d) := congrArg f he
      _ = f c - f d := hsub c d
  obtain ⟨h1,h2⟩ := hs (f a) (f b) (f c) (f d)
    (hm a ha) (hm b hb) (hm c hc) (hm d hd)
    (fun h => hab (hf h)) (fun h => hcd (hf h)) he'
  exact ⟨hf h1, hf h2⟩

/-- Distinct normalized differences in a multiplicatively closed Sidon set
    occupy disjoint multiplicative cosets. -/
theorem distinct_cosets {K : Type*} [Field K] (M : Set K)
    (h1 : (1 : K) ∈ M)
    (hmul : ∀ a b : K, a ∈ M → b ∈ M → a*b ∈ M)
    (hnz : ∀ a ∈ M, a ≠ 0)
    (hs : ∀ a b c d : K, a ∈ M → b ∈ M → c ∈ M → d ∈ M →
      a ≠ b → c ≠ d → a-b = c-d → a=c ∧ b=d)
    (a b z : K) (ha : a ∈ M) (hb : b ∈ M) (hz : z ∈ M)
    (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    a-1 ≠ z*(b-1) := by
  intro he
  have hbz : z*b ≠ z := by
    intro h
    have hzero : z*(b-1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.mp hzero with hzero | hzero
    · exact hnz z hz hzero
    · exact hb1 (sub_eq_zero.mp hzero)
  have he' : a-1 = z*b-z := by
    simpa only [mul_sub, mul_one] using he
  obtain ⟨hfirst,hsecond⟩ := hs a 1 (z*b) z ha h1 (hmul z b hz hb) hz ha1 hbz he'
  apply hab
  rw [← hsecond, one_mul] at hfirst
  exact hfirst

end Erdos552.MultiplierSidon

#print axioms Erdos552.MultiplierSidon.transport
#print axioms Erdos552.MultiplierSidon.distinct_cosets
