import Regular14OffsetSound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

namespace Erdos132.RegularFourteenOffsets

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def angle : ℝ := Real.pi/7
noncomputable def cosTrace (n : ℕ) : ℝ := 2*Real.cos ((n:ℝ)*angle)
noncomputable def generator : ℝ := cosTrace 1

private theorem trace_zero : cosTrace 0=2 := by simp [cosTrace]

private theorem trace_recurrence (n : ℕ) :
    cosTrace (n+2)=generator*cosTrace (n+1)-cosTrace n := by
  let x : ℝ := ((n:ℝ)+2)*angle
  let y : ℝ := (n:ℝ)*angle
  have mean : (x+y)/2=((n:ℝ)+1)*angle := by dsimp [x,y]; ring
  have diff : (x-y)/2=angle := by dsimp [x,y]; ring
  have eq := Real.cos_add_cos x y
  rw [mean,diff] at eq
  dsimp [x,y] at eq
  simp only [cosTrace, generator, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
             one_mul]
  linear_combination 2*eq

theorem generator_cubic : generator^3-generator^2-2*generator+1=0 := by
  have two : cosTrace 2=generator^2-2 := by
    have eq := trace_recurrence 0
    change cosTrace 2=generator*generator-cosTrace 0 at eq
    rw [trace_zero] at eq
    linear_combination eq
  have three : cosTrace 3=generator^3-3*generator := by
    have eq := trace_recurrence 1
    change cosTrace 3=generator*cosTrace 2-generator at eq
    rw [two] at eq
    linear_combination eq
  have four : cosTrace 4=generator^4-4*generator^2+2 := by
    have eq := trace_recurrence 2
    change cosTrace 4=generator*cosTrace 3-cosTrace 2 at eq
    rw [three,two] at eq
    linear_combination eq
  have reflection : cosTrace 4 = -cosTrace 3 := by
    have step : (4:ℝ)*angle=Real.pi-3*angle := by unfold angle; ring
    norm_num only [cosTrace, Nat.cast_ofNat]
    rw [step, Real.cos_pi_sub]
    ring
  rw [three,four] at reflection
  have f : (generator+2)*(generator^3-generator^2-2*generator+1)=0 := by
    linear_combination reflection
  apply (mul_eq_zero.mp f).resolve_left
  have c : 0 < Real.cos angle := Real.cos_pos_of_mem_Ioo
    ⟨by unfold angle; linarith [Real.pi_pos], by unfold angle; linarith [Real.pi_pos]⟩
  simp only [generator, cosTrace, Nat.cast_one, one_mul]
  linarith

def cheb : Nat → Cubic
  | 0 => Cubic.constant 2
  | 1 => ⟨0,1,0⟩
  | n+2 => Cubic.sub (Cubic.mul ⟨0,1,0⟩ (cheb (n+1))) (cheb n)

theorem cheb_value : ∀ n, value generator (cheb n)=cosTrace n
  | 0 => by simp [cheb,trace_zero]
  | 1 => by simp [cheb,value,generator]
  | n+2 => by
      rw [cheb, value_sub, value_mul generator_cubic, cheb_value (n+1), cheb_value n,
          trace_recurrence n]
      simp [value]

private theorem old_table : ∀ i : Fin 7,
    old i.val = Cubic.sub (Cubic.constant 2) (cheb (i.val+1)) := by decide +kernel

private theorem half_table : ∀ i : Fin 7,
    Cubic.add (Cubic.constant 2) (cheb (2*i.val+1)) = Cubic.constant 0 ∨
    ∃ j : Fin 3, Cubic.add (Cubic.constant 2) (cheb (2*i.val+1))=halfSq j.val := by
  decide +kernel

theorem old_cos (i : Fin 7) : value generator (old i.val) = 2-cosTrace (i.val+1) := by
  rw [old_table i,value_sub,value_constant,cheb_value] <;> norm_num

noncomputable def half (i : Fin 7) : ℝ :=
   2*Real.cos ((((2*i.val+1:ℕ):ℝ)*angle)/2)

private theorem half_square (i : Fin 7) :
    (half i)^2=2+cosTrace (2*i.val+1) := by
  let x := (((2*i.val+1:ℕ):ℝ)*angle)/2
  have step : (((2*i.val+1:ℕ):ℝ)*angle)=2*x := by dsimp [x]; ring
  change (2*Real.cos x)^2=2+2*Real.cos _
  rw [step,Real.cos_two_mul]
  ring

theorem half_cases (i : Fin 7) : half i=0 ∨ ∃ j : Fin 3, (half i)^2=value generator (halfSq j.val) := by
  have base : (half i)^2 = value generator
      (Cubic.add (Cubic.constant 2) (cheb (2*i.val+1))) := by
    rw [half_square,value_add,value_constant,cheb_value] <;> norm_num
  rcases half_table i with hz | ⟨j,hj⟩
  · left
    rw [hz,value_constant] at base
    norm_num at base <;> nlinarith
  · exact Or.inr ⟨j,by rw [←hj]; exact base⟩

/-- Polar coordinates are used only to express Euclidean distances in C. -/
noncomputable def polar (r a : ℝ) : ℂ := ⟨r*Real.cos a,r*Real.sin a⟩

theorem polar_law (r s a b : ℝ) :
    dist (polar r a) (polar s b)^2 = r^2+s^2-2*r*s*Real.cos (a-b) := by
  rw [dist_eq_norm, ←Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Real.cos_sub]
  change (r*Real.cos a-s*Real.cos b)*(r*Real.cos a-s*Real.cos b)+
    (r*Real.sin a-s*Real.sin b)*(r*Real.sin a-s*Real.sin b)=_
  linear_combination r^2*(Real.sin_sq_add_cos_sq a)+s^2*(Real.sin_sq_add_cos_sq b)

noncomputable def primary (i : Fin 7) : ℝ := dist (polar 1 0)
  (polar 1 (((i.val+1:ℕ):ℝ)*angle))^2
noncomputable def spoke (b : ℝ) (i : Fin 7) : ℝ :=
  dist (polar b (angle/2)) (polar 1 (-((i.val:ℝ)*angle)))^2
noncomputable def secondary (b : ℝ) (i : Fin 14) : ℂ :=
  polar b (angle/2+(i.val:ℝ)*angle)

theorem primary_formula (i : Fin 7) : primary i=value generator (old i.val) := by
  rw [primary,polar_law,old_cos]
  simp [cosTrace,sub_eq_add_neg]
  <;> ring

theorem spoke_formula (b : ℝ) (i : Fin 7) : spoke b i=1+b^2-b*half i := by
  have angle_eq : angle/2-(-((i.val:ℝ)*angle))=
      (((2*i.val+1:ℕ):ℝ)*angle)/2 := by push_cast; ring
  rw [spoke,polar_law,angle_eq]
  unfold half
  ring

private theorem gap_cases :
    ∀ i j : Fin 14, i≠j →
      let x : ℤ := (i.val:ℤ)-(j.val:ℤ)
      let k : ℤ := ((offset i j).val:ℤ)+1
      x=k ∨ x= -k ∨ x=14-k ∨ x=k-14 := by decide +kernel

private theorem congruent_cos {x k : ℤ}
    (h : x=k ∨ x= -k ∨ x=14-k ∨ x=k-14) :
    Real.cos ((x:ℝ)*angle) = Real.cos ((k:ℝ)*angle) := by
  rcases h with h|h|h|h <;> rw [h]
  · simp
  · have a : (((14-k:ℤ):ℝ)*angle)=2*Real.pi-(k:ℝ)*angle := by
      push_cast; unfold angle; ring
    rw [a,Real.cos_two_pi_sub]
  · have a : (((k-14:ℤ):ℝ)*angle)= -(2*Real.pi-(k:ℝ)*angle) := by
      push_cast; unfold angle; ring
    rw [a,Real.cos_neg,Real.cos_two_pi_sub]

theorem secondary_formula (b : ℝ) {i j : Fin 14} (ij : i≠j) :
    dist (secondary b i) (secondary b j)^2 = value generator (old (offset i j).val)*b^2 := by
  have eq := congruent_cos (gap_cases i j ij)
  push_cast at eq
  have angle_eq : angle/2+(i.val:ℝ)*angle-(angle/2+(j.val:ℝ)*angle)
      =((i.val:ℝ)-(j.val:ℝ))*angle := by ring
  rw [secondary,secondary,polar_law,angle_eq,eq,old_cos]
  simp only [cosTrace,Nat.cast_add,Nat.cast_one]
  ring

/-- A subset of the axial secondary polygon at nonunit squared radius cannot
contain three sites whose internal distances all use the primary and spoke palette. -/
theorem secondary_sites_at_most_two (b : ℝ) (hb : b^2≠1)
    (S : Finset (Fin 14))
    (edges : ∀ i∈S, ∀ j∈S, i≠j →
      (∃ k : Fin 7, dist (secondary b i) (secondary b j)^2=primary k) ∨
      ∃ k : Fin 7, dist (secondary b i) (secondary b j)^2=spoke b k) :
    S.card ≤ 2 := by
  apply nonunit_card generator_cubic hb S
  intro i hi j hj ij
  have allowed := edges i hi j hj ij
  rw [secondary_formula b ij] at allowed
  rcases allowed with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact Or.inl ⟨k,hk.trans (primary_formula k)⟩
  · rw [spoke_formula] at hk
    have u : (value generator (old (offset i j).val)-1)*b^2-1 = -b*half k := by
      linear_combination hk
    rcases half_cases k with hz | ⟨c,hc⟩
    · exact Or.inr (Or.inl (by rw [u,hz]; ring))
    · exact Or.inr (Or.inr ⟨c,by rw [u,←hc]; ring⟩)

#print axioms generator_cubic
#print axioms old_cos
#print axioms half_cases
#print axioms secondary_formula
#print axioms secondary_sites_at_most_two

end Erdos132.RegularFourteenOffsets
