import Mathlib

namespace Erdos132.CoarseFiberGeometry

open Finset
noncomputable section

def rareLabels {E D : Type*} [DecidableEq D]
    (edges : Finset E) (d : E → D) (N : ℕ) : Finset D :=
  (edges.image d).filter fun v => (edges.filter fun e => d e = v).card ≤ N

/-- A coarse fiber containing at most N edges certifies every exact label
in it. No injectivity of the reduction is required. -/
theorem rare_of_light {E D K : Type*} [DecidableEq D] [DecidableEq K]
    (edges : Finset E) (d : E → D) (red : D → K) (N : ℕ)
    (e : E) (he : e ∈ edges)
    (h : (edges.filter fun f => red (d f) = red (d e)).card ≤ N) :
    d e ∈ rareLabels edges d N := by
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
  apply le_trans (card_le_card ?_) h
  intro f hf
  obtain ⟨hf', heq⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hf', congrArg red heq⟩

/-- Every light realized coarse label contributes a distinct rare exact
label, even when the map loses much of the exact profile. -/
theorem light_count {E D K : Type*} [DecidableEq D] [DecidableEq K]
    (edges : Finset E) (d : E → D) (red : D → K) (N : ℕ) :
    ((edges.image (red ∘ d)).filter
      (fun r => (edges.filter fun e => red (d e) = r).card ≤ N)).card ≤
      (rareLabels edges d N).card := by
  classical
  apply le_trans (card_le_card (t := (rareLabels edges d N).image red) ?_) card_image_le
  intro r hr
  obtain ⟨hr', hbound⟩ := mem_filter.mp hr
  obtain ⟨e, he, hr''⟩ := mem_image.mp hr'
  change red (d e) = r at hr''
  exact mem_image.mpr ⟨d e, rare_of_light edges d red N e he
    (by simpa only [hr''] using hbound), hr''⟩

/-- A joint fingerprint never has fewer light realized classes than any
one of its constituent coarse maps. This is a count inequality, not a
claim of injectivity for the fingerprint on exact labels. -/
theorem light_refinement {E D K L : Type*}
    [DecidableEq D] [DecidableEq K] [DecidableEq L]
    (edges : Finset E) (d : E → D) (r : D → K) (s : D → L) (N : ℕ) :
    ((edges.image (r ∘ d)).filter
      (fun x => (edges.filter fun e => r (d e) = x).card ≤ N)).card ≤
    ((edges.image (fun e => (r (d e),s (d e)))).filter
      (fun x => (edges.filter fun e => (r (d e),s (d e)) = x).card ≤ N)).card := by
  let J := (edges.image (fun e => (r (d e),s (d e)))).filter
      (fun x => (edges.filter fun e => (r (d e),s (d e)) = x).card ≤ N)
  apply le_trans (card_le_card (t := J.image Prod.fst) ?_) card_image_le
  intro x hx
  obtain ⟨hx', hb⟩ := mem_filter.mp hx
  obtain ⟨e,he,hx''⟩ := mem_image.mp hx'
  change r (d e) = x at hx''
  refine mem_image.mpr ⟨(r (d e),s (d e)), ?_,hx''⟩
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨e,he,rfl⟩,le_trans (card_le_card ?_) hb⟩
  intro f hf
  obtain ⟨hf',hpair⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hf', (congrArg Prod.fst hpair).trans hx''⟩

def sq {V : Type*} (P : V → Fin 2 → ℝ) (i j : V) : ℝ :=
  (P i 0-P j 0)^2+(P i 1-P j 1)^2

def gram {V : Type*} (P : V → Fin 2 → ℝ) (a b i j : V) : ℝ :=
  2*sq P a b*(sq P a i+sq P a j-sq P i j)-
    (sq P a b+sq P a i-sq P b i)*(sq P a b+sq P a j-sq P b j)

def area {V : Type*} (P : V → Fin 2 → ℝ) (a b i : V) : ℝ :=
  (P b 0-P a 0)*(P i 1-P a 1)-(P b 1-P a 1)*(P i 0-P a 0)

private theorem factor {V : Type*} (P : V → Fin 2 → ℝ) (a b i j : V) :
    gram P a b i j = 4*area P a b i*area P a b j := by
  unfold gram sq area
  ring

/-- Four sites cannot carry a single positive squared-distance label in
the plane. The proof is the anchored rank-one Gram identity. -/
theorem no_four_equidistant {V : Type*} (P : V → Fin 2 → ℝ)
    (a b c e : V) (t : ℝ) (ht : 0 < t)
    (hab : sq P a b = t) (hac : sq P a c = t)
    (hae : sq P a e = t) (hbc : sq P b c = t)
    (hbe : sq P b e = t) (hce : sq P c e = t) : False := by
  have h : gram P a b c c * gram P a b e e = (gram P a b c e)^2 := by
    rw [factor P a b c c, factor P a b e e, factor P a b c e]
    ring
  have hself (i : V) : sq P i i = 0 := by simp [sq]
  unfold gram at h
  simp only [hab,hac,hae,hbc,hbe,hce,hself] at h
  ring_nf at h
  nlinarith [pow_pos ht 4]

/-- A light coarse fiber containing all six edges of four sites gives two
rare distances, regardless of how many OTHER exact labels it contains.
Use unordered edges with N=n, or oriented edges with N=2*n. -/
theorem two_of_four_in_light_fiber {V K : Type*} [DecidableEq K]
    (P : V → Fin 2 → ℝ) (E : Finset (V × V)) (red : ℝ → K) (N : ℕ)
    (a b c e : V) (ht : 0 < sq P a b)
    (hE : ∀ p ∈ ({(a,b),(a,c),(a,e),(b,c),(b,e),(c,e)} : Finset (V × V)),
      p ∈ E ∧ red (sq P p.1 p.2) = red (sq P a b))
    (hbound : (E.filter fun p => red (sq P p.1 p.2) = red (sq P a b)).card ≤ N) :
    2 ≤ (rareLabels E (fun p => sq P p.1 p.2) N).card := by
  classical
  let S := rareLabels E (fun p => sq P p.1 p.2) N
  change 2 ≤ S.card
  have mem (p : V × V)
      (hp : p ∈ ({(a,b),(a,c),(a,e),(b,c),(b,e),(c,e)} : Finset (V × V))) :
      sq P p.1 p.2 ∈ S := by
    obtain ⟨he,hr⟩ := hE p hp
    exact rare_of_light E (fun p => sq P p.1 p.2) red N p he
      (by simpa only [hr] using hbound)
  have hab : sq P a b ∈ S := mem (a,b) (by simp)
  by_cases h : 2 ≤ S.card
  · exact h
  · have eq (x : ℝ) (hx : x ∈ S) : x = sq P a b := by
      by_contra hn
      have sub : ({x,sq P a b} : Finset ℝ) ⊆ S := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hab
      have cc := card_le_card sub
      simp [hn] at cc
      exact h cc
    exact False.elim (no_four_equidistant P a b c e (sq P a b) ht rfl
      (eq _ (mem (a,c) (by simp))) (eq _ (mem (a,e) (by simp)))
      (eq _ (mem (b,c) (by simp))) (eq _ (mem (b,e) (by simp)))
      (eq _ (mem (c,e) (by simp))))

/-- An anisotropic residue map detects equality of coordinate pairs by
vanishing of the reduced squared distance. Applies to integer and
algebraic-integer reductions, without requiring the residue map to be
injective. -/
theorem residue_zero_iff {R F : Type*} [CommRing R] [Field F]
    (ρ : R →+* F) (ha : ∀ x y : F, x^2+y^2=0 → x=0 ∧ y=0)
    (a b : R × R) :
    ρ ((a.1-b.1)^2+(a.2-b.2)^2) = 0 ↔
      ρ a.1 = ρ b.1 ∧ ρ a.2 = ρ b.2 := by
  simp only [map_add,map_pow,map_sub]
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := ha _ _ h
    exact ⟨sub_eq_zero.mp hx,sub_eq_zero.mp hy⟩
  · rintro ⟨hx,hy⟩
    simp [hx,hy]

theorem anisotropic_three (x y : ZMod 3) :
    x^2+y^2=0 → x=0 ∧ y=0 := by
  fin_cases x <;> fin_cases y <;> decide

end
end Erdos132.CoarseFiberGeometry

#print axioms Erdos132.CoarseFiberGeometry.rare_of_light
#print axioms Erdos132.CoarseFiberGeometry.light_count
#print axioms Erdos132.CoarseFiberGeometry.light_refinement
#print axioms Erdos132.CoarseFiberGeometry.no_four_equidistant
#print axioms Erdos132.CoarseFiberGeometry.two_of_four_in_light_fiber
#print axioms Erdos132.CoarseFiberGeometry.residue_zero_iff
#print axioms Erdos132.CoarseFiberGeometry.anisotropic_three
