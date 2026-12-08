import ExtendActualAmbientKernel
import PositiveSquareCubeScalarInverse

namespace E138Regularity.Higher
open Finset Matrix
open scoped BigOperators

/-- The true physical Fourier alternative and scalar inverse act on
the same separated original row. Their single-step bounds are uniform
across the remaining independent-row rank and physical degrees. -/
theorem actual_ambient_square_cube_state_step {r d Q D N t : ℕ}
    (A : Matrix (Fin r) (Fin d) ℤ) (u : Fin d → ℝ)
    (dp : 0<d) (qp : 0<Q) (sizeD : 2^100≤D) (sizeN : 2^60*D^20≤N)
    (degree : t+1=2 ∨ t+1=3)
    (free : LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row)
    (inside : u ∈ originalIntegerRowKernel A) :
    let L := 8*Q
    let m := 16*d^2*L
    let W := m*L
    (∀ i j, |A i j|≤(W:ℤ)) → 2*W^d≤D →
    (∀ j≤d, j.factorial*W^j≤D) →
    (∃ n ∈ range N, ∀ i, |((n:ℝ)+1)^(t+1)*u i-(round (((n:ℝ)+1)^(t+1)*u i):ℝ)|<
      (2*(Q:ℝ))⁻¹) ∨
    ∃ (k v : Fin d → ℤ) (g q : ℕ) (a : ℤ) (child : Fin d → ℝ),
      let B : Matrix (Fin (r+1)) (Fin d) ℤ := Fin.cons k A
      LinearIndependent ℝ (B.map (Int.castRingHom ℝ)).row ∧
      (∀ i j, |B i j|≤(W:ℤ)) ∧ r+1≤d ∧ child ∈ originalIntegerRowKernel B ∧
      0<q*g ∧ q*g≤D^12 ∧ (∀ i, |(v i:ℝ)|≤D) ∧
      (N:ℝ)^(t+1)*|(q:ℝ)*(∑ j,(k j:ℝ)*u j)-(a:ℝ)|≤(D:ℝ)^33 ∧
      ∀ i, ((q*g:ℕ):ℝ)^(t+1)*u i-(((q*g:ℕ):ℝ)^t*(a:ℝ))*(v i:ℝ)-child i=
        (((q*g:ℕ):ℝ)^t*((q:ℝ)*(∑ j,(k j:ℝ)*u j)-(a:ℝ)))*(v i:ℝ) := by
  intro L m W bound signalHeight cofHeight
  have Dp : 0<D := lt_of_lt_of_le (by decide) sizeD
  have Np : 0<N := lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos Dp 20)) sizeN
  have wp : 0<W := by dsimp only [W,m,L]; positivity
  have wr : 0<(W:ℝ) := by exact_mod_cast wp
  have Dr : 0<(D:ℝ) := by exact_mod_cast Dp
  rcases true_polynomial_power_hit_or_new_normal d Q N (t+1) dp qp Np
      (originalIntegerRowKernel A : Set (Fin d → ℝ)) u inside with hit | ⟨k,kcap,sep,signal⟩
  · exact Or.inl hit
  right
  have target : (D:ℝ)⁻¹≤((W:ℝ)⁻¹)^d/2 := by
    rw [inv_pow,inv_eq_one_div,inv_eq_one_div,div_div,div_le_div_iff₀ Dr (by positivity)]
    have hr : 2*(W:ℝ)^d≤D := by exact_mod_cast signalHeight
    nlinarith only [hr]
  obtain ⟨q,a,qpos,qcap,err⟩ := positive_square_cube_uniform_scalar_inverse
    (∑ j,(k j:ℝ)*u j) (t+1) D N degree Dp sizeN (target.trans signal)
  obtain ⟨linear,maxRow,rankRoom,v,g,gpos,gh,vh,project⟩ :=
    true_cofactor_extends_physical_state A k free bound kcap u inside sep
  obtain ⟨child,here,formula⟩ := project q t a
  have gh' : g≤D := by
    have cap : (((r+1).factorial:ℤ)*(W:ℤ)^(r+1))≤(D:ℤ) := by
      exact_mod_cast cofHeight (r+1) rankRoom
    exact_mod_cast gh.trans cap
  have vh' (i : Fin d) : |(v i:ℝ)|≤D := by
    have cap : (r.factorial:ℤ)*(W:ℤ)^r≤(D:ℤ) := by exact_mod_cast cofHeight r (by omega)
    exact_mod_cast (vh i).trans cap
  have qBig : q≤D^11 := qcap.trans (calc
    _ ≤ D*D^10 := Nat.mul_le_mul_right _ (le_trans (by decide : 2^32≤2^100) sizeD)
    _ = _ := by ring)
  have bCap : q*g≤D^12 := (Nat.mul_le_mul qBig gh').trans_eq (by ring)
  have const : (2:ℝ)^89≤D := by
    exact_mod_cast (le_trans (by decide : 2^89≤2^100) sizeD)
  have err' : (N:ℝ)^(t+1)*|(q:ℝ)*(∑ j,(k j:ℝ)*u j)-(a:ℝ)|≤(D:ℝ)^33 :=
    err.trans ((mul_le_mul_of_nonneg_right const (by positivity : 0≤(D:ℝ)^32)).trans_eq (by ring))
  exact ⟨k,v,g,q,a,child,linear,maxRow,rankRoom,here,Nat.mul_pos qpos gpos,bCap,vh',err',formula⟩

end E138Regularity.Higher
