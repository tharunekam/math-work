import Regular14OffsetData
import Mathlib.Tactic

namespace Erdos132.RegularFourteenOffsets

def value (t : ℝ) (x : Cubic) : ℝ := x.a + x.b*t + x.c*t^2

@[simp] theorem value_constant (t : ℝ) (a : Int) :
    value t (Cubic.constant a) = (a : ℝ) := by simp [value, Cubic.constant]

@[simp] theorem value_add (t : ℝ) (x z : Cubic) :
    value t (Cubic.add x z) = value t x + value t z := by
  simp [value, Cubic.add]
  <;> ring

@[simp] theorem value_neg (t : ℝ) (x : Cubic) :
    value t (Cubic.neg x) = -value t x := by
  simp [value, Cubic.neg]
  <;> ring

@[simp] theorem value_sub (t : ℝ) (x z : Cubic) :
    value t (Cubic.sub x z) = value t x - value t z := by
  simp [Cubic.sub, sub_eq_add_neg]

theorem value_mul {t : ℝ} (ht : t^3-t^2-2*t+1=0) (x z : Cubic) :
    value t (Cubic.mul x z) = value t x * value t z := by
  simp only [value, Cubic.mul, Int.cast_add, Int.cast_sub, Int.cast_mul,
             Int.cast_ofNat]
  linear_combination -((x.b : ℝ)*z.c + (x.c : ℝ)*z.b +
                         (x.c : ℝ)*z.c*(t+1)) * ht

theorem value_sq {t : ℝ} (ht : t^3-t^2-2*t+1=0) (x : Cubic) :
    value t (Cubic.sq x) = (value t x)^2 := by
  rw [Cubic.sq, value_mul ht, pow_two]

theorem value_ne_of_norm {t : ℝ} (ht : t^3-t^2-2*t+1=0) {x : Cubic}
    (hn : x.norm ≠ 0) : value t x ≠ 0 := by
  have product : value t x * value t x.adj = (x.norm : ℝ) := by
    rw [← value_mul ht]
    simp only [value, Cubic.norm, Cubic.mul, Cubic.adj, Int.cast_add,
               Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  intro hx
  rw [hx, zero_mul] at product
  apply hn
  exact_mod_cast product.symm

def evalFactor (t y : ℝ) : Factor → ℝ
  | .line c b => value t c + value t b*y
  | .quad c b a => value t c + value t b*y + value t a*y^2

private theorem lin_lin {c b h e y : ℝ} (u : c+b*y=0) (v : h+e*y=0) :
    b*h-c*e=0 := by
  have hc : c = -b*y := by linarith only [u]
  have hh : h = -e*y := by linarith only [v]
  rw [hc, hh]
  ring

private theorem lin_quad {c b h e d y : ℝ} (u : c+b*y=0)
    (v : h+e*y+d*y^2=0) : d*c^2-e*(c*b)+h*b^2=0 := by
  have hc : c = -b*y := by linarith only [u]
  have hh : h = -e*y-d*y^2 := by linarith only [v]
  rw [hc, hh]
  ring

private theorem quad_quad {c b a h e d y : ℝ}
    (u : c+b*y+a*y^2=0) (v : h+e*y+d*y^2=0) :
    (a*h-c*d)^2-(a*e-b*d)*(b*h-c*e)=0 := by
  have hc : c = -b*y-a*y^2 := by linarith only [u]
  have hh : h = -e*y-d*y^2 := by linarith only [v]
  rw [hc, hh]
  ring

theorem resultant_zero {t y : ℝ} (ht : t^3-t^2-2*t+1=0) {f g : Factor}
    (hf : evalFactor t y f = 0) (hg : evalFactor t y g = 0) :
    value t (resultant f g) = 0 := by
  cases f <;> cases g <;>
    simp only [resultant, lineQuad, value_add, value_sub, value_mul ht, value_sq ht,
               evalFactor] at hf hg ⊢
  · exact lin_lin hf hg
  · exact lin_quad hf hg
  · exact lin_quad hg hf
  · exact quad_quad hf hg

theorem checked_cell (i j : Fin 7) (k l : Fin 10) (ordered : i < j) :
    (resultant (factor i.val k.val) (factor j.val l.val)).norm ≠ 0 := by
  have hr : row i.val = true := by
    fin_cases i <;> first
      | exact row_0 | exact row_1 | exact row_2 | exact row_3
      | exact row_4 | exact row_5 | exact row_6
  have hb := (List.all_eq_true.mp hr) j.val (List.mem_range.mpr j.isLt)
  have neq : ¬ j.val ≤ i.val := Nat.not_le_of_lt ordered
  have blockOK : block i.val j.val = true := by simpa [neq] using hb
  have kOK := (List.all_eq_true.mp blockOK) k.val (List.mem_range.mpr k.isLt)
  have lOK := (List.all_eq_true.mp kOK) l.val (List.mem_range.mpr l.isLt)
  simpa [cell] using lOK

/-- At nonunit secondary radius, each occupied offset supplies a factor root. -/
def Admitted (t y : ℝ) (i : Fin 7) : Prop :=
  ∃ k : Fin 10, evalFactor t y (factor i.val k.val) = 0

theorem unique_offset {t y : ℝ} (ht : t^3-t^2-2*t+1=0)
    {i j : Fin 7} (hi : Admitted t y i) (hj : Admitted t y j) : i=j := by
  obtain ⟨k,hk⟩ := hi
  obtain ⟨l,hl⟩ := hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((value_ne_of_norm ht (checked_cell i j k l h))
                      (resultant_zero ht hk hl))
  · exact h
  · exact False.elim ((value_ne_of_norm ht (checked_cell j i l k h))
                      (resultant_zero ht hl hk))

private theorem old_nonzero {t : ℝ} (ht : t^3-t^2-2*t+1=0) (i : Fin 7) :
    value t (old i.val) ≠ 0 := by
  apply value_ne_of_norm ht
  fin_cases i <;> decide +kernel

private theorem skip_covers :
    ∀ i j : Fin 7, i ≠ j → ∃ k : Fin 6, skip i.val k.val = j.val := by
  decide +kernel

/-- The squared palette test for an offset in a secondary regular 14-gon. -/
def InPalette (t y : ℝ) (i : Fin 7) : Prop :=
  let a := value t (old i.val)
  (∃ j : Fin 7, a*y = value t (old j.val)) ∨
  (a-1)*y-1=0 ∨
  ∃ j : Fin 3, ((a-1)*y-1)^2=value t (halfSq j.val)*y

theorem admitted_of_palette {t y : ℝ} (ht : t^3-t^2-2*t+1=0) (hy : y≠1)
    {i : Fin 7} (allowed : InPalette t y i) : Admitted t y i := by
  rcases allowed with ⟨j, h⟩ | h | ⟨j,h⟩
  · have ne : i ≠ j := by
      intro eqij
      subst j
      have hz : value t (old i.val)*(y-1)=0 := by linear_combination h
      exact hy (by have h1 := (mul_eq_zero.mp hz).resolve_left (old_nonzero ht i)
                   linarith)
    obtain ⟨k, hk⟩ := skip_covers i j ne
    have h6 : k.val < 6 := k.isLt
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    simp only [factor, if_pos h6, hk, evalFactor, value_neg]
    linarith only [h]
  · refine ⟨6, ?_⟩
    simp [factor, evalFactor, value_sub]
    <;> linarith only [h]
  · have h3 : j.val < 3 := j.isLt
    let k : Fin 10 := ⟨j.val+7, by omega⟩
    have large : ¬k.val < 6 := by dsimp [k]; omega
    have different : k.val ≠ 6 := by dsimp [k]; omega
    have index : k.val-7 = j.val := by dsimp [k]; omega
    refine ⟨k, ?_⟩
    simp only [factor, if_neg large, if_neg different, index, evalFactor,
               value_sub, value_mul ht, value_sq ht, value_constant, Int.cast_one,
               Int.cast_neg, Int.cast_ofNat]
    linear_combination h

def offset (i j : Fin 14) : Fin 7 :=
  let d := (i.val+14-j.val)%14
  Fin.ofNat 7 ((min d (14-d))-1)

private theorem no_equilateral :
    ∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        offset i j = offset i k → offset i j = offset j k → False := by
  decide +kernel

theorem nonunit_card {t y : ℝ} (ht : t^3-t^2-2*t+1=0) (hy : y≠1)
    (S : Finset (Fin 14))
    (edges : ∀ i∈S, ∀ j∈S, i≠j → InPalette t y (offset i j)) : S.card ≤ 2 := by
  classical
  have unique (i : Fin 14) (hi : i∈S) (j : Fin 14) (hj : j∈S) (ne : i≠j) :
      Admitted t y (offset i j) := admitted_of_palette ht hy (edges i hi j hj ne)
  by_cases pair : ∃ i∈S, ∃ j∈S, i≠j
  · obtain ⟨i,hi,j,hj,ij⟩ := pair
    have cover : S ⊆ {i,j} := by
      intro k hk
      by_cases ik : i=k
      · simp [←ik]
      by_cases jk : j=k
      · simp [←jk]
      exact False.elim (no_equilateral i j k ij ik jk
        (unique_offset ht (unique i hi j hj ij) (unique i hi k hk ik))
        (unique_offset ht (unique i hi j hj ij) (unique j hj k hk jk)))
    exact (Finset.card_le_card cover).trans (by simp [ij])
  · have small : S.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      by_contra h
      exact pair ⟨i,hi,j,hj,h⟩)
    omega

#print axioms admitted_of_palette
#print axioms nonunit_card

#print axioms value_mul
#print axioms value_ne_of_norm
#print axioms checked_cell
#print axioms unique_offset

end Erdos132.RegularFourteenOffsets
