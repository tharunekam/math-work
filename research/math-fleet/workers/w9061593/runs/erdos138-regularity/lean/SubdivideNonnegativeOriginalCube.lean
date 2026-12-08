import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Subdivide a genuine common-step cube into shorter, equally sized
cubes. The last box on an axis may extend past the original endpoint;
nonnegativity pays for those extra values. One translated small cube
retains the stated positive normalized signal. -/
theorem subdivide_nonnegative_original_cube {G : Type} [AddCommGroup G] {n M L N : ℕ}
    (mp : 0<M) (lp : 0<L) (np : 0<N) (short : L≤M) (cover : M≤N*L)
    (b : Fin n → G) (q : G) (W : (Fin n → G) → ℝ) (wn : ∀ x, 0≤W x)
    {β : ℝ} (bp : 0≤β)
    (average : β≤𝔼 j : Fin n → Fin M, W (fun i => b i+(j i).val • q)) :
    ∃ b' : Fin n → G, β/(N:ℝ)^n≤𝔼 j : Fin n → Fin L, W (fun i => b' i+(j i).val • q) := by
  classical
  let X := Fin n → Fin M
  let A := Fin n → Fin N
  let Y := Fin n → Fin L
  letI : Nonempty (Fin M) := ⟨⟨0,mp⟩⟩
  letI : Nonempty (Fin L) := ⟨⟨0,lp⟩⟩
  letI : Nonempty (Fin N) := ⟨⟨0,np⟩⟩
  let key (j : X) : A × Y := (fun i => ⟨(j i).val/L,(Nat.div_lt_iff_lt_mul lp).mpr ((j i).isLt.trans_le cover)⟩,
    fun i => ⟨(j i).val%L,Nat.mod_lt _ lp⟩)
  have inj : Function.Injective key := by
    intro u v e
    funext i
    apply Fin.ext
    have a := congrArg (fun z : A × Y => (z.1 i).val) e
    have k := congrArg (fun z : A × Y => (z.2 i).val) e
    change (u i).val/L=(v i).val/L at a
    change (u i).val%L=(v i).val%L at k
    rw [←Nat.mod_add_div (u i).val L,←Nat.mod_add_div (v i).val L,a,k]
  let start (a : A) (i : Fin n) := b i+((a i).val*L) • q
  let V (z : A × Y) := W (fun i => start z.1 i+(z.2 i).val • q)
  have equals (u : X) : V (key u)=W (fun i => b i+(u i).val • q) := by
    congr 1
    funext i
    change (b i+((u i).val/L*L) • q)+((u i).val%L) • q=b i+(u i).val • q
    rw [add_assoc,←add_nsmul,Nat.mul_comm ((u i).val/L) L,Nat.div_add_mod]
  have dom : (∑ u : X, W (fun i => b i+(u i).val • q))≤∑ a : A, ∑ k : Y, V (a,k) := calc
    _ = ∑ u : X, V (key u) := sum_congr rfl (fun u _ => (equals u).symm)
    _ = ∑ z ∈ (univ : Finset X).map (Function.Embedding.ofInjective key inj), V z := (sum_map _ _ _).symm
    _ ≤ ∑ z : A × Y, V z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => wn _)
    _ = _ := Fintype.sum_prod_type _
  rw [Fintype.expect_eq_sum_div_card] at average
  have xm := (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card X))).mp average
  have limited : (Fintype.card Y:ℝ)≤Fintype.card X := by
    simp only [X,Y,Fintype.card_fun,Fintype.card_fin]
    exact_mod_cast Nat.pow_le_pow_left short n
  have gain := (mul_le_mul_of_nonneg_left limited bp).trans (xm.trans dom)
  have npos : 0<(N:ℝ)^n := by positivity
  have yp : 0<(Fintype.card Y:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Y)
  by_contra! poor
  have strict (a : A) : (∑ k : Y, V (a,k))<(β/(N:ℝ)^n)*(Fintype.card Y:ℝ) := by
    have h := poor (start a)
    rw [Fintype.expect_eq_sum_div_card] at h
    exact (div_lt_iff₀ yp).mp h
  have all := Finset.sum_lt_sum_of_nonempty (s:=univ) Finset.univ_nonempty (fun a _ => strict a)
  simp only [sum_const,card_univ,nsmul_eq_mul,A,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at all
  have upper : (N:ℝ)^n*(β/(N:ℝ)^n*(Fintype.card Y:ℝ))=β*(Fintype.card Y:ℝ) := by
    field_simp [npos.ne']
  rw [upper] at all
  exact gain.not_gt all

end E138Regularity.Higher
