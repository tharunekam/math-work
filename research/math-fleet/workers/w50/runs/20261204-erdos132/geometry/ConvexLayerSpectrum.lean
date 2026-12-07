import AltmanPublished
import OMAReductions.R_erdos_132_R2

namespace Erdos132.ConvexLayerSpectrum

open scoped Classical
open OMA.S_erdos_132 (rareDistances)

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def lengths (A : Finset Plane) := A.offDiag.image (fun p => dist p.1 p.2)
noncomputable def peel (A : Finset Plane) :=
  A.filter (fun p => p ∈ convexHull ℝ (↑(A.erase p) : Set Plane))

private theorem lengths_mono {C A : Finset Plane} (sub : C ⊆ A) :
    lengths C ⊆ lengths A := by
  rintro d hd
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨sub hx,sub hy,hne⟩,rfl⟩

/-- Each layer is strictly convex, so Altman's bound applies with the spectrum of A. -/
private theorem one_layer {S A : Finset Plane} (sub : S ⊆ A) :
    (S \ peel S).card ≤ 2*(lengths A).card+1 := by
  classical
  let C := S \ peel S
  have extreme (p : Plane) (hp : p ∈ C) :
      p ∉ convexHull ℝ (↑(C.erase p) : Set Plane) := by
    intro h
    have hm := Finset.mem_sdiff.mp hp
    apply hm.2
    refine Finset.mem_filter.mpr ⟨hm.1, ?_⟩
    apply convexHull_mono ?_ h
    intro y hy
    obtain ⟨hne,hyC⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_erase.mpr ⟨hne,(Finset.mem_sdiff.mp hyC).1⟩
  have alt : C.card / 2 ≤ (lengths C).card := OMA.solution C extreme
  have incl : C ⊆ A := fun _ hx => sub (Finset.mem_sdiff.mp hx).1
  have hcard := Finset.card_le_card (lengths_mono incl)
  change C.card ≤ 2*(lengths A).card+1
  omega

theorem layer_budget (A : Finset Plane) (k : ℕ) :
    (A \ peel^[k] A).card ≤ k*(2*(lengths A).card+1) := by
  classical
  let b := 2*(lengths A).card+1
  have it (j : ℕ) : peel^[j] A ⊆ A := OMA.R_erdos_132_R2.peel_iter_subset A j
  have steps (j : ℕ) : A.card ≤ (peel^[j] A).card + j*b := by
    induction j with
    | zero => simp
    | succ j ih =>
      let S := peel^[j] A
      have h := one_layer (it j)
      have ps : peel S ⊆ S := Finset.filter_subset _ _
      have he := Finset.card_sdiff_of_subset ps
      have hp := Finset.card_le_card ps
      change (S \ peel S).card ≤ b at h
      change A.card ≤ S.card + j*b at ih
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      change A.card ≤ (peel S).card + (j*b+b)
      omega
  rw [Finset.card_sdiff_of_subset (it k)]
  change A.card - (peel^[k] A).card ≤ k*b
  have h := steps k
  omega

/-- A quantitative lower bound using only previously published geometric inputs. -/
theorem rare_of_layer_capacity (A : Finset Plane) {k : ℕ} (hk : 1 ≤ k)
    (hd : k ≤ (lengths A).card)
    (capacity : (4*k-3)*(k*(2*(lengths A).card+1)) ≤ A.card) :
    k ≤ (rareDistances A).card :=
  OMA.R_erdos_132_R2.rare_ge_of_small_peel A hk hd
    ((Nat.mul_le_mul_left _ (layer_budget A k)).trans capacity)

/-- A bound on the size of any real planar configuration in terms of its total
number of realized distances and the number of rare distances. -/
theorem size_le (A : Finset Plane) :
    let s := (A.offDiag.image (fun p => dist p.1 p.2)).card
    let R := (rareDistances A).card
    A.card ≤ 2 + (4*R+1)*((R+1)*(2*s+1)) := by
  classical
  let s := (lengths A).card
  let R := (rareDistances A).card
  change A.card ≤ 2 + (4*R+1)*((R+1)*(2*s+1))
  by_cases hA : 2 ≤ A.card
  · by_cases hs : R+1 ≤ s
    · by_contra! h
      have eq : 4*(R+1)-3 = 4*R+1 := by omega
      have cp : (4*(R+1)-3)*((R+1)*(2*s+1)) ≤ A.card := by rw [eq]; omega
      have bad : R+1 ≤ R := rare_of_layer_capacity A (by omega) hs cp
      omega
    · have c : A.card-2 ≤ 2*s^2 := OMA.R_erdos_132_R2.card_sub_two_le_two_mul_sq A hA
      have hmul := Nat.mul_le_mul (show s ≤ R+1 by omega) (show 2*s ≤ 2*s+1 by omega)
      have c' : 2*s^2 ≤ (R+1)*(2*s+1) := by nlinarith only [hmul]
      have hfac : 1 ≤ 4*R+1 := by omega
      have hfin := Nat.mul_le_mul_right ((R+1)*(2*s+1)) hfac
      rw [Nat.one_mul] at hfin
      omega
  · omega

/-- In any sequence of expanding planar sets whose distance counts are sublinear
in their cardinalities, the rare-distance counts tend to infinity. The hypotheses
spell out divergence and little-o using only natural-number inequalities. -/
theorem rare_grows_of_sublinear (A : ℕ → Finset Plane)
    (expands : ∀ B : ℕ, ∃ N : ℕ, ∀ i ≥ N, B < (A i).card)
    (sublinear : ∀ c : ℕ, ∃ N : ℕ, ∀ i ≥ N,
      c * ((A i).offDiag.image (fun p => dist p.1 p.2)).card ≤ (A i).card)
    (M : ℕ) : ∃ N : ℕ, ∀ i ≥ N, M ≤ (rareDistances (A i)).card := by
  classical
  let C := (4*M+1)*(M+1)
  obtain ⟨N₁, h₁⟩ := expands (4+2*C)
  obtain ⟨N₂, h₂⟩ := sublinear (4*C)
  refine ⟨max N₁ N₂, ?_⟩
  intro i hi
  let s := ((A i).offDiag.image (fun p => dist p.1 p.2)).card
  let R := (rareDistances (A i)).card
  change M ≤ R
  by_contra! small
  have he := h₁ i ((le_max_left _ _).trans hi)
  have hs : (4*C)*s ≤ (A i).card := h₂ i ((le_max_right _ _).trans hi)
  have hr : (4*R+1)*(R+1) ≤ C :=
    Nat.mul_le_mul (by omega : 4*R+1 ≤ 4*M+1) (by omega : R+1 ≤ M+1)
  have hg : (A i).card ≤ 2+C*(2*s+1) := calc
    (A i).card ≤ 2+(4*R+1)*((R+1)*(2*s+1)) := size_le (A i)
    _ = 2+((4*R+1)*(R+1))*(2*s+1) := by rw [Nat.mul_assoc]
    _ ≤ 2+C*(2*s+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
  have hd := Nat.mul_le_mul_left 2 hg
  have id : 2*(2+C*(2*s+1)) = (4+2*C)+(4*C)*s := by ring
  rw [id] at hd
  omega

/-- A distance with at most j larger realized lengths is supported on the first
j+1 convex layers. Its multiplicity is bounded by the total number of lengths,
uniformly in the number of points. -/
theorem multiplicity_of_upper_rank (A : Finset Plane) {d : ℝ} {j : ℕ}
    (hd : d ∈ lengths A) (hr : ((lengths A).filter (d < ·)).card ≤ j) :
    OMA.S_erdos_132.pairMultiplicity A d ≤
      (4*j+1)*((j+1)*(2*(lengths A).card+1)) := by
  classical
  let S := A \ peel^[j+1] A
  have outside {x y : Plane} (hy : y ∈ A) (he : dist x y = d) :
      x ∉ peel^[j+1] A := by
    intro hx
    have hg := OMA.R_erdos_132_R2.upper_rank_ge_of_mem_peel A (j+1) hx hy
    rw [he] at hg
    change j+1 ≤ ((lengths A).filter (d < ·)).card at hg
    omega
  have same : A.offDiag.filter (fun e => dist e.1 e.2 = d) =
      S.offDiag.filter (fun e => dist e.1 e.2 = d) := by
    ext ⟨x,y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, S, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hx,hy,hne⟩,he⟩
      exact ⟨⟨⟨hx,outside hy he⟩,⟨hy,outside hx ((dist_comm y x).trans he)⟩,hne⟩,he⟩
    · rintro ⟨⟨⟨hx,_⟩,⟨hy,_⟩,hne⟩,he⟩
      exact ⟨⟨hx,hy,hne⟩,he⟩
  have eq : OMA.S_erdos_132.pairMultiplicity A d =
      OMA.S_erdos_132.pairMultiplicity S d := by
    unfold OMA.S_erdos_132.pairMultiplicity
    rw [same]
  have sub : S ⊆ A := Finset.sdiff_subset
  have ranks : (lengths S).filter (d < ·) ⊆ (lengths A).filter (d < ·) := by
    intro t ht
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨lengths_mono sub hm, hlt⟩
  have hs := (Finset.card_le_card ranks).trans hr
  rw [eq]
  exact (OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank S
    (OMA.R_erdos_132_R2.dist_pos_of_mem_image hd) hs).trans
    (Nat.mul_le_mul_left _ (layer_budget A (j+1)))

/-- For sublinear spectra, every fixed upper rank has sublinear multiplicity,
uniformly over all realized distances of that rank or less. -/
theorem upper_multiplicities_are_sublinear (A : ℕ → Finset Plane)
    (sublinear : ∀ c : ℕ, ∃ N : ℕ, ∀ i ≥ N, c*(lengths (A i)).card ≤ (A i).card)
    (j c : ℕ) : ∃ N : ℕ, ∀ i ≥ N, ∀ d ∈ lengths (A i),
      ((lengths (A i)).filter (d < ·)).card ≤ j →
      c*OMA.S_erdos_132.pairMultiplicity (A i) d ≤ (A i).card := by
  classical
  let B := (4*j+1)*(j+1)
  obtain ⟨N, hN⟩ := sublinear (c*(B*3))
  refine ⟨N, ?_⟩
  intro i hi d hd hr
  let s := (lengths (A i)).card
  have spos : 0 < s := Finset.card_pos.mpr ⟨d,hd⟩
  have hb : 2*s+1 ≤ 3*s := by omega
  have hm : OMA.S_erdos_132.pairMultiplicity (A i) d ≤ B*(2*s+1) := by
    simpa only [B, Nat.mul_assoc] using multiplicity_of_upper_rank (A i) hd hr
  calc
    c*OMA.S_erdos_132.pairMultiplicity (A i) d ≤ c*(B*(2*s+1)) := Nat.mul_le_mul_left c hm
    _ ≤ c*(B*(3*s)) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left B hb)
    _ = (c*(B*3))*s := by ring
    _ ≤ (A i).card := hN i hi

end Erdos132.ConvexLayerSpectrum
