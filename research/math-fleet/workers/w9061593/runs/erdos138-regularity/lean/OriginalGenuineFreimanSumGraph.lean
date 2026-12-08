import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace E138Regularity.Higher.FreimanRank

/-- Actual pairs of input and output h-sums, including repeated original
row sites. No ambient finiteness of the output is required. -/
def genuineSumGraph {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (h : ℕ) (R : Set G) (f : G→H) : Set (G×H) :=
  {z | ∃ s : Multiset G, (∀ ⦃x⦄, x∈s → x∈R) ∧ s.card=h ∧ s.sum=z.1 ∧ (s.map f).sum=z.2}

/-- Projection on the original physical h-sum is injective on the entire
honest graph sumset. This is precisely where the original Freiman law is used. -/
theorem genuine_sum_graph_first_injective {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {h : ℕ} {R : Set G} {f : G→H} (law : IsAddFreimanHom h R Set.univ f) :
    Set.InjOn Prod.fst (genuineSumGraph h R f) := by
  intro u hu v hv eq
  obtain ⟨s,hs,cs,is,os⟩ := hu
  obtain ⟨t,ht,ct,it,ot⟩ := hv
  apply Prod.ext eq
  exact os.symm.trans ((law.map_sum_eq_map_sum hs ht cs ct (is.trans (eq.trans it.symm))).trans ot)

/-- The full h-fold relation graph has at most p values at the original
prime modulus, regardless of the number of output coordinates. -/
theorem genuine_sum_graph_card_le_prime {p h : ℕ} [NeZero p] {H : Type*} [AddCommMonoid H]
    {R : Set (ZMod p)} {f : ZMod p→H} (law : IsAddFreimanHom h R Set.univ f) :
    Nat.card (genuineSumGraph h R f)≤p := by
  let first (z : genuineSumGraph h R f) : ZMod p := z.val.1
  have inject : Function.Injective first := fun u v eq =>
    Subtype.ext (genuine_sum_graph_first_injective law u.property v.property eq)
  calc
    _ ≤ Nat.card (ZMod p) := Nat.card_le_card_of_injective first inject
    _ = p := by rw [Nat.card_eq_fintype_card,ZMod.card]

/-- The simple exact planar integer ledger after disjoint simplex-interior
counting. This preserves the stronger dependence on the boundary size. -/
theorem planar_triangulation_arithmetic (h N B E T M : ℚ)
    (nonneg : 1≤h) (boundary : B≤N) (edges : E=3*N-B-3) (triangles : T=2*N-B-2)
    (count : N+(h-1)*E+(h-1)*(h-2)/2*T≤M) :
    h*(h+1)/2*N-h^2+1≤M := by
  rw [edges,triangles] at count
  have bound := mul_le_mul_of_nonneg_left boundary
    (div_nonneg (mul_nonneg (by linarith only [nonneg]) (sub_nonneg.mpr nonneg)) (by norm_num))
  nlinarith only [count,bound]

end E138Regularity.Higher.FreimanRank
