import LinearSmallPalettes
import NonlinearSmallGrams

namespace Erdos132.CompleteSmallGrams
open Erdos132.PlanarGram (Plane sqDist gramPolynomial gram_eq_zero)
open Erdos132.SmallWordPolarization (key Measured)
open Erdos132.LinearSmallPalettes
open Erdos132.SmallNormalizedGram (Normalized word_nine_physical dodecagon_physical)

private def wrap (i : Nat) : Fin 12 := ⟨i%12,Nat.mod_lt _ (by decide)⟩

private theorem value_pos {n w : Nat} {p : Fin n ↪ Plane} {v : Nat → ℝ}
    (m : Measured w p v) (i j : Fin n) (separate : i≠j) (c : Nat) (label : key w i j=c) :
    0<v c := by
  have h := m i j
  rw [if_neg separate,label] at h
  exact h ▸ pow_pos (dist_pos.mpr (p.injective.ne separate)) 2

private theorem normalize {w : Nat} {p : Fin 12 ↪ Plane} {v : Nat → ℝ} (m : Measured w p v)
    (bounded : ∀ i j : Fin 12, i≠j → key w i j<6)
    (L : ℝ) (values : List ℝ) (palette : ∀ c<6, v c=L*(values[c]?).getD 0) :
    Normalized (fun i => p (wrap i)) L w values := by
  intro i j order upper
  have hi : i<12 := by omega
  have hi' : (wrap i).val=i := Nat.mod_eq_of_lt hi
  have hj' : (wrap j).val=j := Nat.mod_eq_of_lt upper
  have unequal : wrap i≠wrap j := by
    intro eq
    have impl := congrArg Fin.val eq
    rw [hi',hj'] at impl
    omega
  have tag : key w (wrap i) (wrap j)=w/8^(i*(23-i)/2+j-i-1)%8 := by
    simp only [key,if_neg unequal,hi',hj',min_eq_left order.le,max_eq_right order.le]
  have edge := m (wrap i) (wrap j)
  rw [if_neg unequal] at edge
  have scale := palette _ (bounded _ _ unequal)
  rw [tag] at edge scale
  exact edge.trans scale

/-- The nonlinearly constrained triangular word has integer squared palette
3,9,12,4,7,1 in its actual graph colour order. -/
theorem lattice_nine (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (m : Measured 269960776705672110622190099634727415671375380426794222854720 p v) :
    0<v 5 ∧ v 0=3*v 5 ∧ v 1=9*v 5 ∧ v 2=12*v 5 ∧ v 3=4*v 5 ∧ v 4=7*v 5 := by
  obtain ⟨h0,h1,h2⟩ := ratios12_9 p v m
  let L := v 3
  let y := v 4/L
  let z := v 5/L
  have pos : 0<L := value_pos m 0 6 (by decide) 3 rfl
  have sy : L*y=v 4 := by dsimp [y]; field_simp [pos.ne']
  have sz : L*z=v 5 := by dsimp [z]; field_simp [pos.ne']
  have palette (c : Nat) (h : c<6) : v c=L*(([y-1,z+2,3,1,y,z] : List ℝ)[c]?).getD 0 := by
    interval_cases c
    · change v 0=L*(y-1)
      rw [mul_sub,sy,mul_one]
      exact h0
    · change v 1=L*(z+2)
      rw [mul_add,sz]
      dsimp [L]
      linarith
    · change v 2=L*3
      dsimp [L]
      linarith
    · change v 3=L*1
      simp [L]
    · exact sy.symm
    · exact sz.symm
  have norm := normalize m (by decide) L _ palette
  obtain ⟨sum,small⟩ := word_nine_physical _ L y z pos.ne' norm
  have s : v 4+v 5=2*L := by
    calc v 4+v 5 = L*(y+z) := by rw [mul_add,sy,sz]
         _ = 2*L := by rw [sum,mul_comm]
  have t : 4*v 5=L := by
    calc 4*v 5 = L*(4*z) := by rw [← sz]; ring
         _ = L := by rw [small,mul_one]
  change v 4+v 5=2*v 3 at s
  change 4*v 5=v 3 at t
  change 0<v 3 at pos
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- The undecorated regular twelve-gon word has squared palette
{2−√3,1,2,3,2+√3,4}, up to scale. The two conjugate values may exchange. -/
theorem bare_dodecagon (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (m : Measured 254623015858083744418587238998769092747720082412810695189576 p v) :
    ∃ L>0, v 0=4*L ∧ v 2=2*L ∧ v 4=L ∧ v 5=3*L ∧
      v 1+v 3=4*L ∧ (v 3)^2-4*v 3*L+L^2=0 := by
  obtain ⟨h0,h1⟩ := ratios12_13 p v m
  let L := v 2/2
  let t := v 3/L
  let y := v 4/L
  let z := v 5/L
  have p2 := value_pos m 0 4 (by decide) 2 rfl
  have p5 := value_pos m 0 10 (by decide) 5 rfl
  have pos : 0<L := by dsimp [L]; linarith
  have posZ : 0<z := div_pos p5 pos
  have st : L*t=v 3 := by dsimp [t]; field_simp [pos.ne']
  have sy : L*y=v 4 := by dsimp [y]; field_simp [pos.ne']
  have sz : L*z=v 5 := by dsimp [z]; field_simp [pos.ne']
  have palette (c : Nat) (h : c<6) : v c=L*(([4,-t+y+z,2,t,y,z] : List ℝ)[c]?).getD 0 := by
    interval_cases c
    · change v 0=L*4
      dsimp [L]
      linarith
    · change v 1=L*(-t+y+z)
      rw [mul_add,mul_add,mul_neg,st,sy,sz]
      linarith
    · change v 2=L*2
      dsimp [L]
      ring
    · exact st.symm
    · exact sy.symm
    · exact sz.symm
  have normalized := normalize m (by decide) L _ palette
  obtain ⟨hy,hz,root⟩ := dodecagon_physical _ L t y z pos.ne' posZ normalized
  rw [hy,mul_one] at sy
  rw [hz] at sz
  refine ⟨L,pos,?_,?_,sy.symm,?_,?_,?_⟩
  · dsimp [L]; linarith
  · dsimp [L]; ring
  · linarith
  · linarith
  · rw [← st]
    linear_combination L^2*root

/-- The six squared values of this centered twelve-gon word satisfy the
two conjugate chord equations and all rational ratios directly, before scaling. -/
theorem punctured_centered_dodecagon (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (m : Measured 28486278694088444732495722988162509444086336250936176779840 p v) :
    0<v 4 ∧ v 0=3*v 4 ∧ v 1=2*v 4 ∧ v 2+v 3=4*v 4 ∧ v 5=4*v 4 ∧
      (v 2)^2-4*v 2*v 4+(v 4)^2=0 := by
  have pos := value_pos m 0 9 (by decide) 4 rfl
  obtain ⟨a,b,c,d⟩ := ratios12_8 p v m
  have determinant := gram_eq_zero (p 0) (p 1) (p 2) (p 3)
  simp only [sqDist] at determinant
  rw [m 0 1,m 0 2,m 0 3,m 1 2,m 1 3,m 2 3] at determinant
  change gramPolynomial (v 0) (v 0) (v 1) (v 0) (v 3) (v 2)=0 at determinant
  have asdiff : v 3=4*v 4-v 2 := by linarith
  rw [a,b,asdiff] at determinant
  unfold gramPolynomial at determinant
  have product : ((-18:ℝ)*v 4)*((v 2)^2-4*v 2*v 4+(v 4)^2)=0 := by
    linear_combination determinant
  have nz : (-18:ℝ)*v 4≠0 := mul_ne_zero (by norm_num) pos.ne'
  exact ⟨pos,a,b,c,d,(mul_eq_zero.mp product).resolve_left nz⟩

/-- The six squared values of this centered twelve-gon word satisfy the
two conjugate chord equations and all rational ratios directly, before scaling. -/
theorem full_centered_dodecagon (p : Fin 13 ↪ Plane) (v : Nat → ℝ)
    (m : Measured 30768374290079373291504606938789421191324857571732865452409839526464 p v) :
    0<v 4 ∧ v 0=3*v 4 ∧ v 1=2*v 4 ∧ v 2+v 3=4*v 4 ∧ v 5=4*v 4 ∧
      (v 2)^2-4*v 2*v 4+(v 4)^2=0 := by
  have pos := value_pos m 0 9 (by decide) 4 rfl
  obtain ⟨a,b,c,d⟩ := ratios13_1 p v m
  have determinant := gram_eq_zero (p 0) (p 1) (p 2) (p 3)
  simp only [sqDist] at determinant
  rw [m 0 1,m 0 2,m 0 3,m 1 2,m 1 3,m 2 3] at determinant
  change gramPolynomial (v 0) (v 0) (v 1) (v 0) (v 3) (v 2)=0 at determinant
  have asdiff : v 3=4*v 4-v 2 := by linarith
  rw [a,b,asdiff] at determinant
  unfold gramPolynomial at determinant
  have product : ((-18:ℝ)*v 4)*((v 2)^2-4*v 2*v 4+(v 4)^2)=0 := by
    linear_combination determinant
  have nz : (-18:ℝ)*v 4≠0 := mul_ne_zero (by norm_num) pos.ne'
  exact ⟨pos,a,b,c,d,(mul_eq_zero.mp product).resolve_left nz⟩

/-- The quadratic chord pair determines the two irrational squared lengths,
including their common scale and the option of exchanging their labels. -/
theorem conjugate_chords (a b L : ℝ) (sum : a+b=4*L)
    (root : a^2-4*a*L+L^2=0) :
    (a=(2-Real.sqrt 3)*L ∧ b=(2+Real.sqrt 3)*L) ∨
    (a=(2+Real.sqrt 3)*L ∧ b=(2-Real.sqrt 3)*L) := by
  have square : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have factor : (a-(2-Real.sqrt 3)*L)*(a-(2+Real.sqrt 3)*L)=0 := by
    calc (a-(2-Real.sqrt 3)*L)*(a-(2+Real.sqrt 3)*L) =
          (a^2-4*a*L+L^2)+(3-(Real.sqrt 3)^2)*L^2 := by ring
         _=0 := by rw [root,square]; ring
  rcases mul_eq_zero.mp factor with lower|upper
  · have ha := sub_eq_zero.mp lower
    exact Or.inl ⟨ha,by linarith⟩
  · have ha := sub_eq_zero.mp upper
    exact Or.inr ⟨ha,by linarith⟩

theorem sorted_dodecagon_palette (L : ℝ) (positive : 0<L) :
    0<(2-Real.sqrt 3)*L ∧ (2-Real.sqrt 3)*L<L ∧ L<2*L ∧
    2*L<3*L ∧ 3*L<(2+Real.sqrt 3)*L ∧ (2+Real.sqrt 3)*L<4*L := by
  have root : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have a : 1<Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have b : Real.sqrt 3<2 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have aL := mul_lt_mul_of_pos_right a positive
  have bL := mul_lt_mul_of_pos_right b positive
  exact ⟨mul_pos (by linarith) positive,by linarith,by linarith,
    by linarith,by linarith,by linarith⟩

end Erdos132.CompleteSmallGrams
#print axioms Erdos132.CompleteSmallGrams.lattice_nine
#print axioms Erdos132.CompleteSmallGrams.bare_dodecagon
#print axioms Erdos132.CompleteSmallGrams.punctured_centered_dodecagon
#print axioms Erdos132.CompleteSmallGrams.full_centered_dodecagon

#print axioms Erdos132.CompleteSmallGrams.conjugate_chords
#print axioms Erdos132.CompleteSmallGrams.sorted_dodecagon_palette
