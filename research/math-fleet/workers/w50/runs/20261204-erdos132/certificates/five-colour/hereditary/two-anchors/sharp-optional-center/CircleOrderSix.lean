import CircleRootEnclosure

namespace Erdos132.CircleOrderSix
open Finset ComplexConjugate CircleRootEnclosure RegularCoreRecognition
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open scoped Classical Pointwise

/-- A unit complex number at unit chordal distance from 1 is a primitive
sixth root. The calculation includes both complex conjugate orientations. -/
theorem equilateral_primitive {z : ℂ} (unit : ‖z‖=1) (chord : ‖z-1‖=1) :
    IsPrimitiveRoot z 6 := by
  have h0 : z*conj z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit];norm_num
  have h1 : (z-1)*conj (z-1)=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,chord];norm_num
  rw [map_sub,map_one] at h1
  have sum : z+conj z=1 := by linear_combination -h1+h0
  have poly : z^2-z+1=0 := by linear_combination z*sum-h0
  have cube : z^3=-1 := by linear_combination (z+1)*poly
  have six : z^6=1 := calc
    _ = (z^3)^2 := by ring
    _ = _ := by rw [cube];norm_num
  have no1 : z≠1 := by intro eq;norm_num [eq] at poly
  have no2 : z^2≠1 := by
    intro p
    have v : z=2 := by linear_combination p-poly
    norm_num [v] at p
  have no3 : z^3≠1 := by rw [cube];norm_num
  have no4 : z^4≠1 := by
    intro p
    have w : z^4= -z := calc
      _=z^3*z := by ring
      _=_ := by rw [cube];ring
    have v : z= -1 := by linear_combination w-p
    norm_num [v] at poly
  have no5 : z^5≠1 := by
    intro p
    have w : z^5= -(z^2) := calc
      _=z^3*z^2 := by ring
      _=_ := by rw [cube];ring
    have q : z^2= -1 := by linear_combination w-p
    have v : z=0 := by linear_combination q-poly
    norm_num [v] at poly
  refine ⟨six,?_⟩
  intro n power
  have modPower : z^(n%6)=1 := by
    calc
      _ = z^(n%6)*((z^6)^(n/6)) := by rw [six,one_pow,mul_one]
      _ = z^(n%6+6*(n/6)) := by rw [pow_add,pow_mul]
      _ = 1 := by rw [Nat.mod_add_div,power]
  apply Nat.dvd_of_mod_eq_zero
  have below := Nat.mod_lt n (by decide : 0<6)
  by_contra bad
  have options : n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
  rcases options with p|p|p|p|p
  · rw [p,pow_one] at modPower;exact no1 modPower
  · rw [p] at modPower;exact no2 modPower
  · rw [p] at modPower;exact no3 modPower
  · rw [p] at modPower;exact no4 modPower
  · rw [p] at modPower;exact no5 modPower

/-- A circumradius realized as a chord creates a sixth-order quotient,
even if the original circle has unequal local chord profiles. -/
theorem radius_quotient {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (occurs : r∈spectrum B) :
    ∃q∈units B o/units B o,IsPrimitiveRoot (q:ℂ) 6 := by
  classical
  obtain ⟨⟨u,v⟩,off,len⟩ := mem_image.mp occurs
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp off
  change dist u v=r at len
  let q := encode o u/encode o v
  have uq : q∈units B o/units B o := Finset.mem_div.mpr
    ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,rfl⟩
  refine ⟨q,uq,equilateral_primitive (data_quotient hr circle uq).1 ?_⟩
  have rv : ‖relative o v‖=r := (relative_norm o v).trans (circle v hv)
  have nz : relative o v≠0 := fun e => by rw [e,norm_zero] at rv; linarith
  have scale : (relative o u-relative o v)=((q:ℂ)-1)*relative o v := by
    dsimp only [q]
    rw [Units.val_div_eq_div_val,value hr circle hu,value hr circle hv]
    field_simp [nz] <;> ring
  have magnitudes := congrArg norm scale
  rw [relative_chord,norm_mul,rv,len] at magnitudes
  exact mul_right_cancel₀ hr.ne' (magnitudes.symm.trans (one_mul r).symm)

/-- A dense finite angular group can contain a circumradius chord only
when its actual order is divisible by six. -/
theorem six_dvd_period {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (occurs : r∈spectrum B)
    (small : 2*(units B o/units B o).card<3*(units B o).card) :
    6∣(units B o/units B o).card := by
  obtain ⟨q,mem,primitive⟩ := radius_quotient hr circle occurs
  obtain ⟨u,hu,_,_,_⟩ := Finset.mem_div.mp mem
  have power := (quotient_iff_pow _ ⟨u,hu⟩ small q).mp mem
  apply primitive.dvd_of_pow_eq_one
  simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun e : ℂˣ => (e:ℂ)) power

end Erdos132.CircleOrderSix
#print axioms Erdos132.CircleOrderSix.equilateral_primitive
#print axioms Erdos132.CircleOrderSix.radius_quotient
#print axioms Erdos132.CircleOrderSix.six_dvd_period
