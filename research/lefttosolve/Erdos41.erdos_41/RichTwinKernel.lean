module
prelude
public import Init.Data.Int.Lemmas
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.RichTwinKernel

def DistinctSix (a b c d e f : Int) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
  b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f

def Weak (A : Int → Prop) : Prop :=
  ∀ a b c d e f, A a → A b → A c → A d → A e → A f →
    DistinctSix a b c d e f → a+b+c ≠ d+e+f

/-- Cofinal pairs of displacement h. The four thresholds let the
certificate be used without an absolute-value or maximum convention. -/
def FarPairs (A : Int → Prop) (h : Int) : Prop :=
  ∀ u v w z : Int, ∃ c, A c ∧ A (c+h) ∧
    u<c ∧ u<c+h ∧ v<c ∧ v<c+h ∧ w<c ∧ w<c+h ∧ z<c ∧ z<c+h

theorem no_double_gap {A : Int → Prop} {h : Int} (weak : Weak A)
    (far : FarPairs A h) (nz : h ≠ 0) (x : Int) (hx : A x) :
    ¬A (x+2*h) := by
  intro hx2
  obtain ⟨a, ha, hah, ax, ahx, ax2, ahx2, _, _, _, _⟩ := far x (x+2*h) x x
  obtain ⟨b, hb, hbh, ba, bha, bah, bhah, _, _, _, _⟩ := far a (a+h) x (x+2*h)
  have distinct : DistinctSix (a+h) (b+h) x a b (x+2*h) := by
    unfold DistinctSix
    omega
  exact (weak (a+h) (b+h) x a b (x+2*h) hah hbh hx ha hb hx2 distinct) (by omega)

private theorem shifted_contradiction {A : Int → Prop} {h a b p q : Int}
    (weak : Weak A) (far : FarPairs A h) (nz : h ≠ 0) (sum : p+q=a+b)
    (hp : A p) (hq : A q) (ha : A (a+h)) (hb : A b)
    (pq : p ≠ q) (pa : p ≠ a+h) (qa : q ≠ a+h)
    (pb : p ≠ b) (qb : q ≠ b) (ab : a+h ≠ b) : False := by
  obtain ⟨c, hc, hch, pc, pch, qc, qch, ac, ach, bc, bch⟩ := far p q (a+h) b
  have distinct : DistinctSix p q (c+h) (a+h) b c := by
    unfold DistinctSix
    omega
  exact (weak p q (c+h) (a+h) b c hp hq hch ha hb hc distinct) (by omega)

/-- Global uniqueness of any proper pair of h-edge starting points
inside the original weak set. Holds for either sign of h. -/
theorem same_side_pair {A : Int → Prop} {h a b p q : Int}
    (weak : Weak A) (far : FarPairs A h) (nz : h ≠ 0)
    (ha : A a) (hah : A (a+h)) (hb : A b) (hbh : A (b+h))
    (hp : A p) (hq : A q) (ab : a ≠ b) (pq : p ≠ q) (sum : p+q=a+b) :
    (p=a ∧ q=b) ∨ (p=b ∧ q=a) := by
  by_cases pa : p=a
  · left; exact ⟨pa,by omega⟩
  by_cases pb : p=b
  · right; exact ⟨pb,by omega⟩
  have qa : q ≠ a := by omega
  have qb : q ≠ b := by omega
  have acrossA : a+h ≠ b := by
    intro cross
    have eqn : a+2*h=b+h := by omega
    exact (no_double_gap weak far nz a ha) (eqn.symm ▸ hbh)
  have acrossB : b+h ≠ a := by
    intro cross
    have eqn : b+2*h=a+h := by omega
    exact (no_double_gap weak far nz b hb) (eqn.symm ▸ hah)
  have which : (p ≠ a+h ∧ q ≠ a+h) ∨ (p ≠ b+h ∧ q ≠ b+h) := by omega
  rcases which with first | second
  · exact False.elim (shifted_contradiction weak far nz sum hp hq hah hb pq
      first.1 first.2 pb qb acrossA)
  · have rev : p+q=b+a := by omega
    exact False.elim (shifted_contradiction weak far nz rev hp hq hbh ha pq
      second.1 second.2 pa qa acrossB)

end Erdos41.RichTwinKernel
#print axioms Erdos41.RichTwinKernel.no_double_gap
#print axioms Erdos41.RichTwinKernel.same_side_pair
