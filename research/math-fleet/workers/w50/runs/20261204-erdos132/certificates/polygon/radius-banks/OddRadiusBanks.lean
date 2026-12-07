import DiamondBalanced

namespace Erdos132.OddRadiusBanks
open Finset
open scoped ComplexConjugate Classical

noncomputable def energy (z : ℂ) : ℂ := z*conj z

private theorem energy_inj {z w : ℂ} (eq : energy z=energy w) : ‖z‖=‖w‖ := by
  simp only [energy,Complex.mul_conj] at eq
  have re := Complex.ofReal_injective eq
  simp only [Complex.normSq_eq_norm_sq] at re
  nlinarith only [re,norm_nonneg z,norm_nonneg w]

/-- Equality of sum and product of squared radii recovers their
unordered pair, including repeated radii. -/
theorem recover (p b q d : ℂ)
    (total : energy p+energy b=energy q+energy d)
    (prod : energy p*energy b=energy q*energy d) :
    (‖p‖=‖q‖ ∧ ‖b‖=‖d‖) ∨ (‖p‖=‖d‖ ∧ ‖b‖=‖q‖) := by
  have factor : (energy p-energy q)*(energy p-energy d)=0 := by
    linear_combination (energy p)*total-prod
  rcases mul_eq_zero.mp factor with eq|eq
  · have same := sub_eq_zero.mp eq
    exact Or.inl ⟨energy_inj same,energy_inj (by linear_combination total-same)⟩
  · have same := sub_eq_zero.mp eq
    exact Or.inr ⟨energy_inj same,energy_inj (by linear_combination total-same)⟩

private theorem square (p b x : ℂ) (xu : ‖x‖=1) :
    (((dist p (b*x))^2 : ℝ):ℂ)=energy p+energy b-(conj p*b)*x-(p*conj b)/x := by
  have xn : x≠0 := by
    rintro rfl
    rw [norm_zero] at xu
    exact zero_ne_one xu
  have cx : conj x=x⁻¹ := by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,xu]
    norm_num
  calc
    _=(p-b*x)*conj (p-b*x) := by rw [dist_eq_norm,Complex.sq_norm,Complex.mul_conj]
    _=_ := by
      rw [map_sub,map_mul,cx]
      unfold energy
      field_simp [xn] <;> ring

/-- Unequal unordered pairs of positive radii give at most eight
ordered matching offsets across two independently rotated odd grids.
Set `p` and `q` along arbitrary reference rays; `b` and `d` carry the
arbitrary phases of the other two rings. -/
theorem physical {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (S : Finset (ℂ×ℂ)) (p b q d : ℂ)
    (pn : p≠0) (bn : b≠0) (qn : q≠0) (dn : d≠0)
    (different : ¬((‖p‖=‖q‖ ∧ ‖b‖=‖d‖) ∨ (‖p‖=‖d‖ ∧ ‖b‖=‖q‖)))
    (roots : ∀e∈S,e.1^m=1 ∧ e.2^m=1) :
    (S.filter (fun e => dist p (b*e.1)=dist q (d*e.2))).card≤8 := by
  classical
  let A := energy p+energy b-(energy q+energy d)
  let B := -(conj p*b)
  let C := -(p*conj b)
  let E := conj q*d
  let H := q*conj d
  have keep {v:ℂ} (ne:v≠0) : conj v≠0 := fun eq =>
    ne ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))
  have alternative : A≠0 ∨ B*C≠E*H := by
    by_cases zero : A=0
    · right
      intro eq
      apply different
      apply recover p b q d (sub_eq_zero.mp zero)
      calc
        _=B*C := by dsimp [energy,B,C]; ring
        _=E*H := eq
        _=_ := by dsimp [energy,E,H]; ring
    · exact Or.inl zero
  apply DiamondBalanced.eight prim odd small _ A B C E H
    (neg_ne_zero.mpr (mul_ne_zero (keep pn) bn)) (neg_ne_zero.mpr (mul_ne_zero pn (keep bn)))
    (mul_ne_zero (keep qn) dn) (mul_ne_zero qn (keep dn)) alternative
  · intro i hi
    exact roots i (mem_filter.mp hi).1
  · rintro ⟨x,y⟩ hi
    obtain ⟨inside,hit⟩ := mem_filter.mp hi
    have unit (w:ℂ) (wr:w^m=1) : ‖w‖=1 := Complex.norm_eq_one_of_pow_eq_one wr (NeZero.ne m)
    have sq := congrArg (fun t : ℝ => ((t^2:ℝ):ℂ)) hit
    change (((dist p (b*x))^2:ℝ):ℂ)=(((dist q (d*y))^2:ℝ):ℂ) at sq
    obtain ⟨xr,yr⟩ := roots (x,y) inside
    rw [square p b x (unit x xr),square q d y (unit y yr)] at sq
    change A+B*x+C/x+E*y+H/y=0
    dsimp [A,B,C,E,H]
    linear_combination sq

end Erdos132.OddRadiusBanks
#print axioms Erdos132.OddRadiusBanks.recover
#print axioms Erdos132.OddRadiusBanks.physical
