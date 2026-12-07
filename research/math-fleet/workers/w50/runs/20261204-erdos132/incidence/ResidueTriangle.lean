import Mathlib

/- Independent arithmetic obstruction. No assumptions on the characteristic
are needed for the equilateral determinant identity itself. -/
namespace Erdos132.ResidueTriangle
open Finset
noncomputable section

def sq {K : Type*} [Field K] (a b : K × K) : K :=
  (a.1-b.1)^2 + (a.2-b.2)^2

def area {K : Type*} [Field K] (a b c : K × K) : K :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem area_identity {K : Type*} [Field K] (a b c : K × K) :
    4 * area a b c ^ 2 =
      4 * sq a b * sq a c - (sq a b + sq a c - sq b c)^2 := by
  unfold area sq
  ring

/-- An equilateral triangle with nonzero squared side in K forces
a square root of three in K. This is valid even without an order. -/
theorem equilateral_root_three {K : Type*} [Field K] (a b c : K × K)
    (t : K) (ht : t ≠ 0)
    (hab : sq a b = t) (hac : sq a c = t) (hbc : sq b c = t) :
    ∃ z : K, z^2 = 3 := by
  have h : 4 * area a b c ^ 2 = 3*t^2 := by
    calc
      _ = 4 * sq a b * sq a c - (sq a b + sq a c - sq b c)^2 :=
        area_identity a b c
      _ = 3*t^2 := by rw [hab,hac,hbc]; ring
  have hh : (2 * area a b c)^2 = 3*t^2 := by
    calc
      _ = 4 * area a b c ^ 2 := by ring
      _ = _ := h
  refine ⟨(2 * area a b c)/t, ?_⟩
  rw [div_pow, hh]
  field_simp [ht]

theorem no_equilateral {K : Type*} [Field K]
    (hns : ∀ z : K, z^2 ≠ 3)
    (a b c : K × K) (t : K) (ht : t ≠ 0)
    (hab : sq a b = t) (hac : sq a c = t) (hbc : sq b c = t) : False := by
  obtain ⟨z,hz⟩ := equilateral_root_three a b c t ht hab hac hbc
  exact hns z hz

def rare {E D : Type*} [DecidableEq D]
    (E₀ : Finset E) (d : E → D) (N : ℕ) : Finset D :=
  (E₀.image d).filter fun v => (E₀.filter fun e => d e = v).card ≤ N

theorem light_mem {E D L : Type*} [DecidableEq D] [DecidableEq L]
    (E₀ : Finset E) (d : E → D) (red : D → L) (N : ℕ) (e : E)
    (he : e ∈ E₀) (h : (E₀.filter fun f => red (d f) = red (d e)).card ≤ N) :
    d e ∈ rare E₀ d N := by
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨e,he,rfl⟩, le_trans (card_le_card ?_) h⟩
  intro f hf
  obtain ⟨hf',hfe⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hf',congrArg red hfe⟩

/-- Three sites suffice, instead of four, when the coordinate field
has no square root of three. E contains unordered pairs represented
with one chosen orientation. The map may be any coarse fingerprint. -/
theorem two_rare_of_triangle_light {K V L : Type*} [Field K] [DecidableEq K] [DecidableEq L]
    (hns : ∀ z : K, z^2 ≠ 3)
    (P : V → K × K) (E₀ : Finset (V × V)) (red : K → L) (N : ℕ)
    (a b c : V) (ht : sq (P a) (P b) ≠ 0)
    (hab : (a,b) ∈ E₀) (hac : (a,c) ∈ E₀) (hbc : (b,c) ∈ E₀)
    (hra : red (sq (P a) (P c)) = red (sq (P a) (P b)))
    (hrb : red (sq (P b) (P c)) = red (sq (P a) (P b)))
    (hlight : (E₀.filter fun p => red (sq (P p.1) (P p.2)) =
      red (sq (P a) (P b))).card ≤ N) :
    2 ≤ (rare E₀ (fun p => sq (P p.1) (P p.2)) N).card := by
  classical
  let d : V × V → K := fun p => sq (P p.1) (P p.2)
  let S := rare E₀ d N
  change 2 ≤ S.card
  have h1 : d (a,b) ∈ S := light_mem E₀ d red N (a,b) hab hlight
  have h2 : d (a,c) ∈ S := light_mem E₀ d red N (a,c) hac
    (by simpa only [d,hra] using hlight)
  have h3 : d (b,c) ∈ S := light_mem E₀ d red N (b,c) hbc
    (by simpa only [d,hrb] using hlight)
  by_contra hn
  have eq (x : K) (hx : x ∈ S) : x = d (a,b) := by
    by_contra hne
    have hs : ({x,d (a,b)} : Finset K) ⊆ S := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact h1
    have hh := card_le_card hs
    simp [hne] at hh
    exact hn hh
  exact no_equilateral hns (P a) (P b) (P c) (sq (P a) (P b)) ht rfl
    (eq _ h2) (eq _ h3)

theorem nonsquare_three_mod_seven (z : ZMod 7) : z^2 ≠ 3 := by
  fin_cases z <;> decide

end
end Erdos132.ResidueTriangle
#print axioms Erdos132.ResidueTriangle.area_identity
#print axioms Erdos132.ResidueTriangle.equilateral_root_three
#print axioms Erdos132.ResidueTriangle.no_equilateral
#print axioms Erdos132.ResidueTriangle.light_mem
#print axioms Erdos132.ResidueTriangle.two_rare_of_triangle_light
#print axioms Erdos132.ResidueTriangle.nonsquare_three_mod_seven
