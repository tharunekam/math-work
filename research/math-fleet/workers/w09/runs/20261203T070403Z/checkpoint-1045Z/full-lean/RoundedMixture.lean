import ComponentMerge
import PartialIteration
import ThreeShape
import TopQOne
import Mathlib.Data.List.OfFn

namespace MO121687.Full
open Finset MvPolynomial

def baseSlots (n s : ℕ) := 2*(n-1-s)
def baseline (n s : ℕ) := baseSlots n s / n
def singletons (n s : ℕ) := baseSlots n s % n

noncomputable def profile {σ : Type*} (n s : ℕ) (xs : List (Poly σ)) : Poly σ :=
  C (1/(n.choose (singletons n s):ℚ)) * component (baseline n s) s (singletons n s) xs

/-- All proper subsets grouped by cardinality, together with the second
empty-subset contribution from the full set. -/
noncomputable def mixture {σ : Type*} (n : ℕ) (xs : List (Poly σ)) : Poly σ :=
  C ((1/2:ℚ)^n) * (profile n 0 xs + ∑ s ∈ range n, profile n s xs)

theorem profile_three {σ : Type*} (n h s : ℕ) (a b c : Poly σ) :
    profile n s (a::b::List.replicate h c) =
      C (1/(n.choose (singletons n s):ℚ)) *
        ((a*b*c^h)^(baseline n s) * threeElem h s (a^2) (b^2) (c^2) *
          threeElem h (singletons n s) a b c) := by
  simp only [profile,component,List.prod_cons,List.prod_replicate,List.map_cons,List.map_replicate,
    elem_three,mul_assoc]

theorem qOne_cert (k g s b : ℕ) (hg : 2≤g) : ComponentCertificate k g 1 s b := by
  intro d _ t ht _
  apply sum_nonneg
  intro i hi
  obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp (ht hi)
  apply mul_nonneg
  · dsimp [gridWeight,layerWeight]; positivity
  · simpa [totalSlots] using TopHinge.qOne_localGap_nonneg g i.1 i.2 d hg hu hv

theorem Below.add {σ : Type*} {p q u v : Poly σ} (h : Below p q) (g : Below u v) :
    Below (p+u) (q+v) := fun m => by simpa only [coeff_add] using add_le_add (h m) (g m)

theorem Below.sum {σ ι : Type*} (S : Finset ι) {f g : ι → Poly σ} (h : ∀ i∈S, Below (f i) (g i)) :
    Below (∑ i∈S,f i) (∑ i∈S,g i) := fun m => by
  simp only [coeff_sum]
  exact sum_le_sum fun i hi => h i hi m

theorem Below.scale {σ : Type*} {p q : Poly σ} {c : ℚ} (h : Below p q) (hc : 0 ≤ c) :
    Below (C c*p) (C c*q) := by simpa only [mul_comm] using h.mul_right (Positive.const hc)

/-- The only arithmetic hypothesis needed by componentwise top merges for
the entire rounded polynomial. Baseline-one profiles are closed analytically. -/
def ZeroCertificates (n cut : ℕ) : Prop :=
  ∀ k g s : ℕ, k+g=n → cut≤k → 2≤g → s<n → baseline n s=0 →
    ComponentCertificate k g 0 s (singletons n s)

theorem mixture_merge {σ : Type*} (n cut : ℕ) (hn : 0<n) (cert : ZeroCertificates n cut) :
    MergeUntil n cut (mixture (σ:=σ) n) := by
  intro pre a z h hlen hcut hh hpos hmax ha hz
  apply Below.scale _ (by positivity)
  have H (s : ℕ) (hs : s<n) :
      Below (profile n s (pre++a::List.replicate h (a+z)))
        (profile n s (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z))) := by
    apply Below.scale _ (by positivity)
    apply component_merge _ _ _ _ _ _ _ hpos hmax ha hz
    have hq : baseline n s < 2 := by
      rw [baseline,Nat.div_lt_iff_lt_mul hn]
      dsimp [baseSlots]; omega
    by_cases hzero : baseline n s = 0
    · rw [hzero]; exact cert _ _ _ hlen hcut (by omega) hs hzero
    · rw [show baseline n s = 1 by omega]
      exact qOne_cert _ _ _ _ (by omega)
  exact (H 0 hn).add (Below.sum _ (fun s hs => H s (mem_range.mp hs)))

private theorem sum_proper {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Finset (Fin n) → α) :
    (∑ t ∈ (univ : Finset (Finset (Fin n))).erase univ, f t) =
      ∑ s∈range n, ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, f t := by
  classical
  let S : Finset (Finset (Fin n)) := univ.erase univ
  have hcard (i : Finset (Fin n)) (hi : i ∈ S) : i.card < n := by
    simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (subset_univ i) (mem_erase.mp hi).1)
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=range n)
    (g:=Finset.card) (fun i hi => mem_range.mpr (hcard i hi)) f]
  apply sum_congr rfl
  intro s hs
  congr 1
  ext t
  simp only [S,mem_filter,mem_erase,mem_univ,true_and,and_true,mem_powersetCard,subset_univ]
  constructor
  · exact And.right
  · intro ht
    refine ⟨?_,ht⟩
    rintro rfl
    have := mem_range.mp hs
    simp at ht; omega

/-- The expression before folding, identical to the contribution in R1.H2
for every proper subset. -/
noncomputable def rawRounded {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (t : Finset (Fin n)) :=
  (∏ i∈t,A i)^2 * (∏ i,A i)^(baseline n t.card) *
    (C (1/(n.choose (singletons n t.card):ℚ)) *
      ∑ T∈(univ : Finset (Fin n)).powersetCard (singletons n t.card), ∏ i∈T,A i)

theorem profile_eq_subset_sum {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (s : ℕ) :
    profile n s (List.ofFn A) =
    ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, rawRounded A t := by
  classical
  rw [profile,component,List.prod_ofFn,List.map_ofFn,elem_ofFn,elem_ofFn]
  calc
    _ = ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, (∏ i∈t,A i)^2 *
        (∏ i,A i)^(baseline n s) * (C (1/(n.choose (singletons n s):ℚ)) *
        ∑ T∈(univ : Finset (Fin n)).powersetCard (singletons n s), ∏ i∈T,A i) := by
      rw [←sum_mul,←sum_mul]
      simp only [Function.comp_apply,Finset.prod_pow]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      rw [rawRounded,(mem_powersetCard.mp ht).2]

/-- Exact algebraic bridge to the originally indexed rounded H2 polynomial. -/
theorem mixture_eq_indexed {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) :
    mixture n (List.ofFn A) = C ((1/2:ℚ)^n) *
      ∑ S : Finset (Fin n), rawRounded A (if S=univ then ∅ else S) := by
  classical
  unfold mixture
  congr 1
  let f (S : Finset (Fin n)) := rawRounded A (if S=univ then ∅ else S)
  change _ = ∑ S, f S
  rw [←sum_erase_add _ f (mem_univ univ),add_comm _ (f univ)]
  congr 1
  · simp [f,profile_eq_subset_sum]
  · rw [sum_proper]
    apply sum_congr rfl
    intro s hs
    rw [profile_eq_subset_sum]
    apply sum_congr rfl
    intro t ht
    have hn : t ≠ univ := by
      rintro rfl
      have h := (mem_powersetCard.mp ht).2
      simp at h
      have := mem_range.mp hs
      omega
    simp [f,hn]

#print axioms profile_three
#print axioms qOne_cert
#print axioms mixture_merge
#print axioms mixture_eq_indexed
end MO121687.Full
