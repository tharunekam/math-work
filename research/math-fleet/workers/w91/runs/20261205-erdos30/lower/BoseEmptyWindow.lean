import BoseRelativeDifference
import EmptyArcLift
import GridPuncture
import Mathlib.Data.Fintype.EquivFin

/-! A long empty translated arc in a quadratic Bose ruler. -/

namespace W38.BoseEmptyWindow

open W38.BoseChowlaField W38.BoseRelativeDifference

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Coordinates on a quadratic extension using 1 and an element outside the base field. -/
def coordinates (θ : E) : F × F →ₗ[F] E where
  toFun z := algebraMap F E z.1 + θ * algebraMap F E z.2
  map_add' x y := by
    change algebraMap F E (x.1+y.1) + θ * algebraMap F E (x.2+y.2) = _
    simp only [map_add]
    ring
  map_smul' c x := by
    change algebraMap F E (c*x.1) + θ * algebraMap F E (c*x.2) =
      c • (algebraMap F E x.1 + θ * algebraMap F E x.2)
    rw [Algebra.smul_def]
    simp only [map_mul]
    ring

theorem coordinates_bijective [Fintype F] [Fintype E]
    (hsize : Fintype.card E = (Fintype.card F)^2)
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    Function.Bijective (coordinates (F := F) θ) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    change algebraMap F E x.1 + θ * algebraMap F E x.2 =
      algebraMap F E y.1 + θ * algebraMap F E y.2 at h
    have h₂ : x.2 = y.2 := by
      by_contra hn
      apply hθ
      refine ⟨(y.1-x.1)/(x.2-y.2), ?_⟩
      have hn' : algebraMap F E (x.2-y.2) ≠ 0 :=
        (map_ne_zero (algebraMap F E)).mpr (sub_ne_zero.mpr hn)
      symm
      rw [map_div₀]
      apply (eq_div_iff hn').mpr
      simp only [map_sub]
      linear_combination h
    rw [h₂] at h
    exact Prod.ext ((algebraMap F E).injective (add_right_cancel h)) h₂
  · simp only [Fintype.card_prod, hsize, pow_two]

/-- The point-direction hypothesis discharges the highest product of linear forms. -/
theorem avoiding_shifted_line [Fintype F] [Fintype E]
    (hsize : Fintype.card E = (Fintype.card F)^2)
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) (a : ℕ → E)
    (L : ℕ) (hL : L ≤ 2*(Fintype.card F-1))
    (hdir : ∀ c : E, ∃ i < L, c*a i ∈ Set.range (algebraMap F E)) :
    ∃ c : E, c ≠ 0 ∧ ∀ i < L, c*a i ∉ Set.range (fun x : F => θ+algebraMap F E x) := by
  classical
  let J := LinearEquiv.ofBijective (coordinates (F := F) θ) (coordinates_bijective hsize θ hθ)
  let u := fun i : ℕ => (J.symm (a i)).2
  let v := fun i : ℕ => (J.symm (θ*a i)).2
  have hcoord (x y : F) (i : ℕ) :
      (J.symm (J (x,y)*a i)).2 = u i*x+v i*y := by
    have hxy : J (x,y)*a i = x • a i + y • (θ*a i) := by
      change (algebraMap F E x + θ*algebraMap F E y)*a i = _
      simp only [Algebra.smul_def]
      ring
    rw [hxy, map_add, map_smul, map_smul]
    change x * u i + y * v i = u i*x+v i*y
    ring
  have htop (x y : F) :
      ∏ i ∈ Finset.range L, (u i*x + v i*y) = 0 := by
    obtain ⟨i,hi,w,hw⟩ := hdir (J (x,y))
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
    rw [← hcoord, ← hw]
    have hJ : J (w,0) = algebraMap F E w := by
      change algebraMap F E w + θ*algebraMap F E 0 = _
      simp
    rw [← hJ, J.symm_apply_apply]
  obtain ⟨x,y,hne,havoid⟩ := W38.GridPuncture.exists_avoiding_linear_forms
    (Finset.range L) u v (by simpa only [Finset.card_range] using hL) htop
  refine ⟨J (x,y), ?_, ?_⟩
  · intro hz
    have hpair : (x,y) = (0 : F × F) := J.injective (hz.trans J.map_zero.symm)
    rcases hne with hx | hy
    · exact hx (congrArg Prod.fst hpair)
    · exact hy (congrArg Prod.snd hpair)
  · intro i hi hmem
    obtain ⟨w,hw⟩ := hmem
    apply havoid i (Finset.mem_range.mpr hi)
    have hJ : J (w,1) = θ + algebraMap F E w := by
      change algebraMap F E w + θ * algebraMap F E 1 = _
      simp [add_comm]
    change θ + algebraMap F E w = J (x,y)*a i at hw
    rw [← hcoord, ← hw, ← hJ, J.symm_apply_apply]

/-- The first s powers of a cyclic generator give all cosets of an embedded
subgroup of order k when the ambient group has order ks. -/
theorem cyclic_coset_cover {U G : Type*} [AddCommGroup U] [AddCommGroup G]
    [Fintype U] [Fintype G] {M : ℕ} [NeZero M] (k s : ℕ) (hk : 0 < k)
    (hM : k*s=M) (hu : Fintype.card U=k) (hg : Fintype.card G=M)
    (e : ZMod M ≃+ G) (f : U →+ G) (hf : Function.Injective f) (c : G) :
    ∃ i < s, ∃ u : U, e (i : ZMod M)+c=f u := by
  classical
  let ψ : Fin s × U → G := fun z => e ((z.1.val : ℕ) : ZMod M)+f z.2
  have hkill (u : U) : k • f u = 0 := by
    rw [← map_nsmul, ← hu, card_nsmul_eq_zero, map_zero]
  have hi : Function.Injective ψ := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change e ((i.val : ℕ) : ZMod M)+f u = e ((j.val : ℕ) : ZMod M)+f v at he
    have hscaled := congrArg (fun z : G => k • z) he
    simp only [nsmul_add, hkill, add_zero, ← map_nsmul] at hscaled
    have hres := e.injective hscaled
    have hcast : ((k*i.val : ℕ) : ZMod M) = ((k*j.val : ℕ) : ZMod M) := by
      simpa only [Nat.cast_mul, nsmul_eq_mul] using hres
    have hi' : k*i.val < M := hM ▸ Nat.mul_lt_mul_of_pos_left i.isLt hk
    have hj' : k*j.val < M := hM ▸ Nat.mul_lt_mul_of_pos_left j.isLt hk
    have hn := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hn
    have hij : i=j := Fin.ext (Nat.eq_of_mul_eq_mul_left hk hn)
    subst j
    exact Prod.ext rfl (hf (add_left_cancel he))
  have hc : Fintype.card (Fin s × U) = Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_fin, hu, hg, ← hM, Nat.mul_comm]
  obtain ⟨⟨i,u⟩,hu'⟩ := ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hi,hc⟩).2 (-c)
  change e ((i.val : ℕ) : ZMod M)+f u = -c at hu'
  refine ⟨i.val,i.isLt,-u,?_⟩
  rw [map_neg]
  calc
    _ = (e ((i.val : ℕ) : ZMod M)+f u+c) - f u := by abel
    _ = _ := by rw [hu']; simp

theorem quadratic_empty_arc [Fintype F] [Fintype E] {M : ℕ} [NeZero M]
    (hsize : Fintype.card E = (Fintype.card F)^2)
    (hq : 2 < Fintype.card F) (hM : M = (Fintype.card F)^2-1)
    (e : ZMod M ≃+ Additive Eˣ) (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    ∃ T : Finset (ZMod M), IsSidon (T : Set (ZMod M)) ∧ T.card=Fintype.card F ∧
      ∃ t : ZMod M, ∀ i : ℕ, i < 2*(Fintype.card F-1) → t+(i : ZMod M) ∉ T := by
  classical
  let b := Fintype.card F
  have hb : 2<b := hq
  have hM' : M=b^2-1 := hM
  let a := fun i : ℕ => ((Additive.toMul (e (i : ZMod M)) : Eˣ) : E)
  have hf : (b-1)*(b+1)=M := by
    rw [hM']
    cases b with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_one]
      ring_nf
      omega
  have hU : Fintype.card (Additive Fˣ) = b-1 := by rw [Fintype.card_additive, Fintype.card_units]
  have hG : Fintype.card (Additive Eˣ) = M := by
    rw [Fintype.card_additive, Fintype.card_units, hsize, hM]
  have hdir (c : E) : ∃ i < 2*(b-1), c*a i ∈ Set.range (algebraMap F E) := by
    by_cases hc : c=0
    · refine ⟨0,by omega,0,?_⟩
      rw [hc, zero_mul, map_zero]
    · let C : Additive Eˣ := Additive.ofMul (Units.mk0 c hc)
      obtain ⟨i,hi,u,hu⟩ := cyclic_coset_cover (b-1) (b+1) (by omega) hf hU hG
        e (baseUnits F E) baseUnits_injective C
      refine ⟨i,by omega,(Additive.toMul u : Fˣ),?_⟩
      have he := congrArg (fun z : Additive Eˣ => ((Additive.toMul z : Eˣ) : E)) hu
      change a i*c = algebraMap F E ((Additive.toMul u : Fˣ) : F) at he
      rw [mul_comm]
      exact he.symm
  obtain ⟨c,hc,havoid⟩ := avoiding_shifted_line hsize θ hθ a (2*(b-1)) (by rfl) hdir
  let S := Finset.univ.image (fun x : F => e.symm (shifted θ hθ x))
  refine ⟨S,?_,?_,?_⟩
  · intro x hx y hy z hz w hw he
    have hmem {g : ZMod M} (hg : g ∈ S) : e g ∈ Set.range (shifted θ hθ) := by
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hg
      exact ⟨a,by rw [← ha, e.apply_symm_apply]⟩
    have hsum : e x + e z = e y + e w := by simpa only [map_add] using congrArg e he
    rcases shifted_range_sidon θ hθ _ (hmem hx) _ (hmem hy) _ (hmem hz) _ (hmem hw) hsum with h | h
    · exact Or.inl ⟨e.injective h.1, e.injective h.2⟩
    · exact Or.inr ⟨e.injective h.1, e.injective h.2⟩
  · exact (Finset.card_image_of_injective Finset.univ (e.symm.injective.comp
      (shifted_injective θ hθ))).trans Finset.card_univ
  · let t := e.symm (Additive.ofMul (Units.mk0 c hc))
    refine ⟨t,?_⟩
    intro i hi hmem
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hmem
    apply havoid i hi
    refine ⟨x,?_⟩
    have he : shifted θ hθ x = Additive.ofMul (Units.mk0 c hc)+e (i : ZMod M) := by
      simpa only [t, e.apply_symm_apply, map_add] using congrArg e hx
    exact congrArg (fun z : Additive Eˣ => ((Additive.toMul z : Eˣ) : E)) he

end

end W38.BoseEmptyWindow
