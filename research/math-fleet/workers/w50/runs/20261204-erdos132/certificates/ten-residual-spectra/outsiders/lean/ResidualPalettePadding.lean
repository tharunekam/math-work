import ResidualAmbient
import ResidualModelData

namespace Erdos132.ResidualCarrierIdentities

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ResidualScreen (Geometry)
open Erdos132.TenResidualExtensions (Carrier)

/-- Extend the realized squared-distance palette to all eight numeric hue names.
Unused names receive distinct values strictly above every named value. -/
theorem complete_palette (n : ℕ) (v : ℕ→ℝ) (small : n≤8)
    (positive : ∀ i<n,0≤v i) (separate : ∀ i<n,∀ j<n,v i=v j→i=j) :
    ∃ f : Fin 8→ℝ, Function.Injective f ∧ (∀ h,0≤f h) ∧ ∀ i<n,f (Fin.ofNat 8 i)=v i := by
  classical
  let T:=∑ i∈Finset.range 8,|v i|
  have nonneg : 0≤T := Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have top {i : ℕ} (hi : i<8) : v i≤T := by
    calc
      _ ≤ |v i| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (fun j _=>abs_nonneg (v j)) (Finset.mem_range.mpr hi)
  let f : Fin 8→ℝ := fun i=>if i.val<n then v i.val else T+1+(i.val:ℝ)
  refine ⟨f,?_,?_,?_⟩
  · intro i j eq
    by_cases hi : i.val<n <;> by_cases hj : j.val<n
    · exact Fin.ext (separate i.val hi j.val hj (by simpa only [f,if_pos hi,if_pos hj] using eq))
    · simp only [f,if_pos hi,if_neg hj] at eq
      have bound:=top i.isLt
      have jp : 0≤(j.val:ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [f,if_neg hi,if_pos hj] at eq
      have bound:=top j.isLt
      have ip : 0≤(i.val:ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [f,if_neg hi,if_neg hj,add_right_inj] at eq
      apply Fin.ext
      exact_mod_cast eq
  · intro i
    by_cases hi : i.val<n
    · simpa only [f,if_pos hi] using positive i.val hi
    · simp only [f,if_neg hi]
      positivity
  · intro i hi
    have hi' : i<8 := by omega
    simp [f,Fin.ofNat,Nat.mod_eq_of_lt hi',hi]

theorem pad_actual (m : ExactModel) (c : Carrier) (g : Geometry) [NeZero g.p] (z : ZMod g.p)
    (β L : ℝ) (scale : 0<L) (ok : dataCheck m c g z=true)
    (descend : ∀ v : Vec,atRoot β v=0 → atRoot z v=0) (P : ℕ→Plane)
    (eqn : ∀ a<c.sites,∀ b<c.sites, realMatrix β m c a b=L*sqDist (P a) (P b)) :
    ∃ values : Fin 8→ℝ, Function.Injective values ∧ (∀ h,0≤values h) ∧
      ∀ i<c.sites,∀ j<c.sites,sqDist (P i) (P j)=values (Fin.ofNat 8 (c.hue i j)) := by
  let u (i : ℕ) := atRoot β (atom m i)/L
  have shape:=shape_checked m c g z ok
  have measured (a b : ℕ) (ha : a<c.sites) (hb : b<c.sites) :
      u (c.hue a b)=sqDist (P a) (P b) := by
    apply (div_eq_iff scale.ne').mpr
    rw [mul_comm]
    exact eqn a ha b hb
  obtain ⟨f,hf,nneg,agrees⟩ := complete_palette g.values.size u shape.2.2.1 (by
    intro i hi
    obtain ⟨_,_,a,ha,b,hb,eq⟩:=atom_checked m c g z ok hi
    rw [←eq,measured a b ha hb]
    exact sq_nonneg _) (by
    intro i hi j hj eq
    exact distinct_atoms m c g z β ok descend hi hj (by simpa only [u,div_left_inj₀ scale.ne'] using eq))
  refine ⟨f,hf,nneg,?_⟩
  intro i hi j hj
  rw [agrees _ (table_checked m c g z ok i j hi hj).1,measured i j hi hj]

theorem distinct_sites (m : ExactModel) (c : Carrier) (g : Geometry) [NeZero g.p] (z : ZMod g.p)
    (β L : ℝ) (ok : dataCheck m c g z=true)
    (descend : ∀ v : Vec,atRoot β v=0 → atRoot z v=0) (P : ℕ→Plane)
    (eqn : ∀ a<c.sites,∀ b<c.sites,realMatrix β m c a b=L*sqDist (P a) (P b))
    {i j : ℕ} (hi : i<c.sites) (hj : j<c.sites) (eq : P i=P j) : i=j := by
  have hzero : (atom m 0).all (fun a=>a==0)=true := by
    unfold dataCheck at ok
    simp only [Bool.and_eq_true] at ok
    tauto
  have zero : atRoot β (atom m 0)=0 := zeros β _ hzero
  have actual : atRoot β (atom m (c.hue i j))=0 := by
    simpa only [eq,sqDist,dist_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using eqn i hi j hj
  have row:=table_checked m c g z ok i j hi hj
  have id:=distinct_atoms m c g z β ok descend row.1 (shape_checked m c g z ok).2.1 (actual.trans zero.symm)
  exact row.2.2.mp id

#print axioms complete_palette
#print axioms pad_actual
#print axioms distinct_sites

end Erdos132.ResidualCarrierIdentities
