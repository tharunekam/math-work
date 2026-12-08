import OriginalFifthCubeRectangleInputs
import UniformOriginalRectangularSeed

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex Polynomial OMA.PhysicalPolarization E138Regularity.Higher
open scoped BigOperators

/-- The true fifth-cube mass of a bounded original function supplies a
single original rectangle package. Its site mass, transverse direction
density and vertical Bohr radius have uniform positive lower bounds, and
the size of its true model dictionary is bounded independently of p. -/
theorem genuine_fifth_cube_original_rectangle_package (α : ℝ) (ap : 0<α) :
    ∃ η r₀ : ℝ, 0<η ∧ 0<r₀ ∧ ∃ M : ℕ, ∀ (p : ℕ) [Fact p.Prime], M≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (D : Finset ((Fin 2 → ZMod p) × ZMod p)) (g : (Fin 3 → ZMod p) → ZMod p)
        (c : TruePhysicalChartPackage 1 p Unit) (v : ℕ) (r : ℝ),
        r₀≤r ∧ η*(p:ℝ)^2≤v ∧ η*(p:ℝ)^2*p≤c.sites.card ∧ c.sites ⊆ D ∧
        (c.models.length:ℝ)*η*r₀^2≤1024 ∧
        c.genuine D (fun w z (_ : Unit) => g (Fin.cons z w))
          [Equiv.swap (0 : Fin 2) 0,Equiv.swap (0 : Fin 2) 1] v r ∧
        (∀ z i w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ D}
          Set.univ (fun t (_ : Unit) => g (Fin.cons z (Function.update w i t)))) ∧
        (∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ D} Set.univ (fun z (_ : Unit) => g (Fin.cons z w))) ∧
        ∀ w z, (w,z) ∈ D → α/2≤Complex.normSq
          (𝔼 x : ZMod p, frequencyIntegrand f (g (Fin.cons z w)) ZMod.stdAddChar (Fin.cons z w) x) := by
  classical
  let d := min 1 (trimmedMass (α/2) (α/2) 3)
  have dp : 0<d := lt_min zero_lt_one (trimmed_mass_pos (by positivity) (by positivity) _)
  have du : d≤1 := min_le_left _ _
  let μ := d^4
  let a := μ/4
  let θ := (a/2)^2
  let e := a^4*θ^4
  let β := e^2/32
  let τ := β^4096*β
  let N := ⌈16384/τ^8⌉₊
  let κ₀ := (1:ℝ)/(1024*((N^14:ℕ):ℝ))
  let r₀ := (κ₀/4)*(τ/2)
  let a₀ := (3*κ₀/8)*((β^8192/4)*(μ/2))
  let Γ₀ := (e/16)^4096*(r₀^2/128)^2
  let η := min (trueGeneratorMass Γ₀ (a₀/4) 2/4) ((r₀/2)*a₀/8)
  have mp : 0<μ := pow_pos dp _
  have mu : μ≤1 := pow_le_one₀ dp.le du
  have ah : 0<a := div_pos mp (by norm_num)
  have sp : 0<θ := pow_pos (div_pos ah (by norm_num)) _
  have su : θ≤1 := pow_le_one₀ (by positivity) (by dsimp only [a]; linarith only [mu] : a/2≤1)
  obtain ⟨rp,apos,ep,seed⟩ := uniform_original_rectangular_seed μ θ mp mu sp su 2
  let M := max (1024*N^14) (max ⌈4/a₀⌉₊ ⌈(1:ℝ)/η⌉₊)
  refine ⟨η,r₀,ep,rp,M,?_⟩
  intro p inst size f hf high
  letI : Fact p.Prime := inst
  have pp : 0<p := (Fact.out : p.Prime).pos
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have xp : 0<p^2 := pow_pos pp _
  have psub : p≤p^2 := by simpa only [pow_one] using Nat.pow_le_pow_right pp (by decide : 1≤2)
  rcases max_le_iff.mp size with ⟨large,more⟩
  rcases max_le_iff.mp more with ⟨af,ef⟩
  have aRoom : 4≤a₀*((p^2:ℕ):ℝ) := by
    have frac : (4:ℝ)/a₀≤((p^2:ℕ):ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast af.trans psub)
    simpa only [mul_comm] using (div_le_iff₀ apos).mp frac
  have eRoom : 1≤η*((p^2:ℕ):ℝ) := by
    have frac : (1:ℝ)/η≤((p^2:ℕ):ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ef.trans psub)
    simpa only [mul_comm] using (div_le_iff₀ ep).mp frac
  obtain ⟨rlo,bnn,T,v,u,tp,vp,up,model,mass,hden,vden⟩ := seed p (p^2) pp xp large aRoom eRoom
  obtain ⟨D,g,dense,horiz,vert,heavy⟩ := original_fifth_cube_separate_rectangle_inputs f hf α ap high
  let F := fun (w : Fin 2 → ZMod p) (z : ZMod p) (_ : Unit) => g (Fin.cons z w)
  let axes := [Equiv.swap (0 : Fin 2) 0,Equiv.swap (0 : Fin 2) 1]
  have obtainPack := original_dense_input_yields_true_package (n:=1) D F dp
    (fun z i w => IsAddFreimanHom.mono (by decide : 2≤6) (horiz z i w))
    (fun w => IsAddFreimanHom.mono (by decide : 2≤6) (vert w))
  have dl : d*((p:ℝ)^2*p)≤D.card :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans dense
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at obtainPack
  simp only [Nat.cast_pow] at model mass hden vden
  obtain ⟨c,valid,sized,subset⟩ := obtainPack axes T v u large tp vp up model dl bnn mass
  have bound := valid.1
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] at bound
  have cap : (c.models.length:ℝ)*η*r₀^2≤1024 := by
    have carried : ((c.models.length:ℝ)*η*r₀^2)*(p:ℝ)^2≤1024*(p:ℝ)^2 := calc
      _ = ((c.models.length:ℝ)*(η*p^2))*r₀^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _))
        (pow_le_pow_left₀ rp.le rlo 2) (sq_nonneg _) (by positivity)
      _ ≤ _ := bound
    by_contra! bad
    exact (not_lt_of_ge carried) (mul_lt_mul_of_pos_right bad (pow_pos pr 2))
  exact ⟨D,g,c,v,_,rlo,hden,vden.trans (by exact_mod_cast sized),subset,cap,valid,horiz,vert,heavy⟩

end E138Regularity.PhysicalProbeSampling
