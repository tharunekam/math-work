import RamseyNearExchange
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos165.SupportConnectivity

open Erdos165.NearExchange

variable {V : Type*} [DecidableEq V]

/-- Every active edge has a near-maximum witness containing its outside endpoint. -/
theorem active_has_member (E : V → V → Prop) {S : Finset V} {r : ℕ} {u x : V}
    (ha : NearActive E S r u x) :
    ∃ I : Finset V, Independent E I ∧ S.card ≤ I.card + r ∧ x ∈ I \ S := by
  obtain ⟨I, hi, hn, f, hf, hm, y, hy, hu⟩ := ha
  refine ⟨I, hi, hn, ?_⟩
  rw [← hy]
  exact y.property

/-- An outside vertex in a near-maximum independent set can be matched to
any specified neighbor in S at the expense of at most one further vertex.
No triangle-free assumption is necessary. -/
theorem activate_of_near_member (E : V → V → Prop) {S I : Finset V}
    {r : ℕ} {u x : V}
    (symm : ∀ v w, E v w → E w v)
    (hS : Independent E S) (hI : Independent E I)
    (hmax : ∀ J : Finset V, Independent E J → J.card ≤ S.card)
    (hnear : S.card ≤ I.card + r)
    (hx : x ∈ I \ S) (hu : u ∈ S) (hxu : E x u) :
    NearActive E S (r + 1) u x := by
  classical
  obtain ⟨f, hf, hmap⟩ := exchange_injection E symm hS hI hmax
  have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
  have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
  have huI : u ∉ I := fun hui => hI x hxI u hui hxu
  have hchoice : ∃ J : Finset V, J ⊆ I ∧ x ∈ J ∧ I.card ≤ J.card + 1 ∧
      ∀ y : ↥(I \ S), (y : V) ∈ J → (y : V) ≠ x → f y ≠ u := by
    by_cases hb : ∃ y : ↥(I \ S), (y : V) ≠ x ∧ f y = u
    · obtain ⟨y, hyx, hyu⟩ := hb
      have hyI : (y : V) ∈ I := (Finset.mem_sdiff.mp y.property).1
      refine ⟨I.erase (y : V), Finset.erase_subset _ _,
        Finset.mem_erase.mpr ⟨Ne.symm hyx, hxI⟩, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hyI]
        have hp : 0 < I.card := Finset.card_pos.mpr ⟨(y : V), hyI⟩
        omega
      · intro z hz _ hzu
        have heq : z = y := hf (hzu.trans hyu.symm)
        exact (Finset.mem_erase.mp hz).1
          (congrArg (fun q : ↥(I \ S) => (q : V)) heq)
    · exact ⟨I, fun _ h => h, hxI, by omega,
        fun y _ hyx hyu => hb ⟨y, hyx, hyu⟩⟩
  obtain ⟨J, hsub, hkeep, hsize, havoid⟩ := hchoice
  have hj : Independent E J := fun v hv w hw => hI v (hsub hv) w (hsub hw)
  have hn : S.card ≤ J.card + (r + 1) := by omega
  let lift : ↥(J \ S) → ↥(I \ S) := fun y =>
    ⟨(y : V), Finset.mem_sdiff.mpr
      ⟨hsub (Finset.mem_sdiff.mp y.property).1, (Finset.mem_sdiff.mp y.property).2⟩⟩
  let g : ↥(J \ S) → V := fun y => if (y : V) = x then u else f (lift y)
  have hg : Function.Injective g := by
    intro p q he
    by_cases hp : (p : V) = x <;> by_cases hq : (q : V) = x
    · exact Subtype.ext (hp.trans hq.symm)
    · have he' : u = f (lift q) := by
        simpa only [g, if_pos hp, if_neg hq] using he
      exact (havoid (lift q) (Finset.mem_sdiff.mp q.property).1 hq he'.symm).elim
    · have he' : f (lift p) = u := by
        simpa only [g, if_neg hp, if_pos hq] using he
      exact (havoid (lift p) (Finset.mem_sdiff.mp p.property).1 hp he').elim
    · have he' : f (lift p) = f (lift q) := by
        simpa only [g, if_neg hp, if_neg hq] using he
      exact Subtype.ext (congrArg (fun z : ↥(I \ S) => (z : V)) (hf he'))
  have hmap' : ∀ y : ↥(J \ S), g y ∈ S \ J ∧ E (y : V) (g y) := by
    intro y
    by_cases hy : (y : V) = x
    · simp only [g, if_pos hy]
      exact ⟨Finset.mem_sdiff.mpr ⟨hu, fun h => huI (hsub h)⟩,
        by rw [hy]; exact hxu⟩
    · have h := hmap (lift y)
      simp only [g, if_neg hy]
      exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h.1).1,
        fun hj => (Finset.mem_sdiff.mp h.1).2 (hsub hj)⟩, h.2⟩
  let z : ↥(J \ S) := ⟨x, Finset.mem_sdiff.mpr ⟨hkeep, hxS⟩⟩
  refine ⟨J, hj, hn, g, hg, hmap', z, rfl, ?_⟩
  simp [g, z]

/-- For a deletion-critical graph it is enough that the independent reference
set I, rather than all of the deleted side A, is anticomplete to the remainder.
Actual edges from A \ I to the remainder do not matter. -/
theorem deletion_bound_of_reference_anticomplete (E : V → V → Prop)
    (symm : ∀ u v, E u v → E v u) (f : ℕ → ℝ)
    {W A X I : Finset V} {a : ℕ}
    (hA : A ⊆ W) (hX : X ⊆ W) (hI : I ⊆ A)
    (hi : Independent E I)
    (hcross : ∀ u ∈ I, ∀ v ∈ W \ (A ∪ X), ¬ E u v)
    (hmax : ∀ J ⊆ W, Independent E J → J.card ≤ a)
    (hcrit : ∀ D ⊆ W, ∀ b : ℕ,
      (∀ J ⊆ W \ D, Independent E J → J.card ≤ b) →
      f a ≤ (D.card : ℝ) + f b) :
    f a - f (a - I.card) ≤ (A.card : ℝ) + (X.card : ℝ) := by
  classical
  have hD : A ∪ X ⊆ W := Finset.union_subset hA hX
  have hcap : ∀ J ⊆ W \ (A ∪ X), Independent E J → J.card ≤ a - I.card := by
    intro J hJ hj
    have hd : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro u hu huv
      exact (Finset.mem_sdiff.mp (hJ huv)).2 (Finset.mem_union.mpr (Or.inl (hI hu)))
    have hsub : I ∪ J ⊆ W := Finset.union_subset (hI.trans hA)
      (hJ.trans Finset.sdiff_subset)
    have hind : Independent E (I ∪ J) := by
      intro u hu v hv
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · exact hi u hu v hv
      · exact hcross u hu v (hJ hv)
      · intro huv
        exact hcross v hv u (hJ hu) (symm u v huv)
      · exact hj u hu v hv
    have hbound := hmax _ hsub hind
    rw [Finset.card_union_of_disjoint hd] at hbound
    omega
  have h := hcrit (A ∪ X) hD (a - I.card) hcap
  have hcard : ((A ∪ X).card : ℝ) ≤ (A.card : ℝ) + (X.card : ℝ) := by
    have hnat : (A ∪ X).card ≤ A.card + X.card := by
      have h := Finset.card_union_add_card_inter A X
      omega
    exact_mod_cast hnat
  linarith

/-- Small closed neighborhoods of independent seeds admit extensions to a
large independent set. This is the finite contrapositive of deletion-criticality,
not a probability or average-degree claim. -/
theorem extension_from_deletion (E : V → V → Prop)
    (symm : ∀ u v, E u v → E v u) (f : ℕ → ℝ)
    {W T D : Finset V} {a b : ℕ}
    (hT : T ⊆ D) (hD : D ⊆ W) (hi : Independent E T)
    (hcross : ∀ u ∈ T, ∀ v ∈ W \ D, ¬ E u v)
    (hcrit : ∀ X ⊆ W, ∀ k : ℕ,
      (∀ J ⊆ W \ X, Independent E J → J.card ≤ k) →
      f a ≤ (X.card : ℝ) + f k)
    (hstrict : (D.card : ℝ) + f b < f a) :
    ∃ I : Finset V, I ⊆ W ∧ T ⊆ I ∧ Independent E I ∧ b + T.card < I.card := by
  classical
  have hex : ∃ J : Finset V, J ⊆ W \ D ∧ Independent E J ∧ b < J.card := by
    by_contra hn
    have hcap : ∀ J ⊆ W \ D, Independent E J → J.card ≤ b := by
      intro J hJ hj
      by_contra hc
      exact hn ⟨J, hJ, hj, by omega⟩
    have hc := hcrit D hD b hcap
    linarith
  obtain ⟨J, hJ, hj, hlarge⟩ := hex
  have hd : Disjoint T J := by
    rw [Finset.disjoint_left]
    intro v hv hvj
    exact (Finset.mem_sdiff.mp (hJ hvj)).2 (hT hv)
  refine ⟨T ∪ J, Finset.union_subset (hT.trans hD)
    (hJ.trans Finset.sdiff_subset), ?_, ?_, ?_⟩
  · intro v hv
    exact Finset.mem_union.mpr (Or.inl hv)
  · intro u hu v hv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hi u hu v hv
    · exact hcross u hu v (hJ hv)
    · intro huv
      exact hcross v hv u (hJ hu) (symm u v huv)
    · exact hj u hu v hv
  · rw [Finset.card_union_of_disjoint hd]
    omega

end Erdos165.SupportConnectivity

#print axioms Erdos165.SupportConnectivity.active_has_member
#print axioms Erdos165.SupportConnectivity.activate_of_near_member
#print axioms Erdos165.SupportConnectivity.deletion_bound_of_reference_anticomplete
#print axioms Erdos165.SupportConnectivity.extension_from_deletion
