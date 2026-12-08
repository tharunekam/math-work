import lemmas.SunDyadicClasses
import lemmas.SunDyadicCoordinates

/-! Quantitative occurrence of minimum second restricted root 3125 in
all sufficiently large dyadic intervals, using distinct coordinate pairs. -/
namespace SunDyadicFamily
open SunBaseNine.CoverBudget SunChannel3125
private theorem boundedPower {X : Nat} (large : 1 ≤ X) :
    ∃ E : Nat, 2*X < 9^E ∧ 9^E ≤ 18*X := by
  have seek (j : Nat) (hit : 2*X < 9^j) : ∃ E : Nat, 2*X < 9^E ∧ 9^E ≤ 18*X := by
    induction j with
    | zero => exact ⟨0,hit,by simp; omega⟩
    | succ j ih =>
      by_cases early : 2*X < 9^j
      · exact ih early
      · exact ⟨j+1,hit,by rw [Nat.pow_succ]; omega⟩
  exact seek (2*X) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2≤9) _))

/-- The first cutoff above the upper endpoint can make any fixed power of
the combined coordinate modulus smaller than the lower endpoint. -/
theorem dyadic_cutoff (D start : Nat) : ∃ X₀ : Nat, ∀ X ≥ X₀, ∃ E ≥ start,
    2*X < 9^E ∧ 9^E ≤ 18*X ∧ coordinateModulus E ^ D < X := by
  obtain ⟨A,hA⟩ := actual_cutoffs_budget D
  let B := max A start
  refine ⟨max 18 (9^B),?_⟩
  intro X large
  have h18 := Nat.le_trans (Nat.le_max_left ..) large
  have hB := Nat.le_trans (Nat.le_max_right ..) large
  obtain ⟨E,hit,cap⟩ := boundedPower (X:=X) (by omega)
  have beyond : B ≤ E := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (n:=9) (by decide) (Nat.le_of_lt h)
    omega
  have small : 2^E ≤ X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      (2^E)^2 = 4^E := by rw [← Nat.pow_mul,Nat.mul_comm E 2,Nat.pow_mul]
      _ ≤ 9^E := Nat.pow_le_pow_left (by decide) E
      _ ≤ 18*X := cap
      _ ≤ X^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ h18
  exact ⟨E,Nat.le_trans (Nat.le_max_right ..) beyond,hit,cap,
    Nat.lt_of_lt_of_le (hA E (Nat.le_trans (Nat.le_max_left ..) beyond)).2 small⟩

private theorem modulus_at_least (E : Nat) : 256 ≤ coordinateModulus E := by
  have hp : 0 < coordinateModulus E := by
    rw [← moduli_product]
    exact List.prod_pos_iff_forall_pos_nat.mpr (moduli_positive E)
  exact Nat.le_trans (by decide : 256 ≤ SunChannel3125.M)
    (Nat.le_of_dvd hp (progression_modulus_dvd E))

private theorem leSqrt {k n : Nat} (sq : k^2 ≤ n) : k ≤ n.sqrt := by
  apply Nat.le_of_not_gt
  intro bad
  have high := Nat.lt_succ_sqrt n
  have low := Nat.mul_le_mul bad bad
  rw [Nat.pow_two] at sq
  omega

private theorem grid_inputs {G X d : Nat} (hG : 256 ≤ G) (hd : 0 < d)
    (cap : G^(12*d) < X) : 8*G ≤ X.sqrt ∧ G ≤ X.sqrt.sqrt := by
  have small := Nat.pow_le_pow_right (n:=G) (by omega) (show 4≤12*d by omega)
  have h := leSqrt (k:=G^2) (n:=X) (by
    rw [← Nat.pow_mul]
    exact Nat.le_trans small (Nat.le_of_lt cap))
  constructor
  · apply Nat.le_trans _ h
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact leSqrt h

private theorem absorb {X G N d : Nat} (hX : 0 < X) (hG : 256 ≤ G) (hd : 0 < d)
    (cap : G^(12*d) < X) (grid : X^3 ≤ (256*G^2*N)^4) :
    X^(3*d-1) ≤ N^(4*d) := by
  have g3 : 256*G^2 ≤ G^3 := by
    calc
      _ ≤ G*G^2 := Nat.mul_le_mul_right _ hG
      _ = G^3 := Nat.pow_succ'.symm
  have lifted := Nat.pow_le_pow_left (Nat.le_trans grid
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right N g3) 4)) d
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at lifted
  have coeff : G^(3*(4*d)) ≤ X := by
    rw [show 3*(4*d)=12*d by omega]
    exact Nat.le_of_lt cap
  have upper := Nat.le_trans lifted (Nat.mul_le_mul_right _ coeff)
  apply Nat.le_of_mul_le_mul_left _ hX
  have ident : X*X^(3*d-1) = X^(3*d) := by
    rw [← Nat.pow_succ',show (3*d-1).succ=3*d by omega]
  rwa [ident]
private theorem grid_list {A B : Nat} {P : Nat → Prop} (v : Fin A × Fin B → Nat)
    (inj : ∀ i j, v i = v j → i = j) (good : ∀ i, P (v i)) :
    ∃ xs : List Nat, xs.length = A*B ∧ xs.Pairwise (· < ·) ∧ ∀ n ∈ xs, P n := by
  by_cases hb : B = 0
  · exact ⟨[],by simp [hb],by simp,by simp⟩
  have bp : 0 < B := by omega
  let idx (i : Fin (A*B)) : Fin A × Fin B :=
    (⟨i.val / B,(Nat.div_lt_iff_lt_mul bp).mpr i.isLt⟩, ⟨i.val%B,Nat.mod_lt _ bp⟩)
  let f (i : Fin (A*B)) := v (idx i)
  have finj {i j : Fin (A*B)} (h : f i = f j) : i = j := by
    have eq := inj (idx i) (idx j) h
    have x := congrArg (fun k : Fin A × Fin B => k.1.val) eq
    have y := congrArg (fun k : Fin A × Fin B => k.2.val) eq
    change i.val/B=j.val/B at x
    change i.val%B=j.val%B at y
    apply Fin.ext
    calc
      i.val = i.val%B + B*(i.val/B) := (Nat.mod_add_div ..).symm
      _ = j.val%B + B*(j.val/B) := by rw [x,y]
      _ = j.val := Nat.mod_add_div ..
  let l := List.ofFn f
  have distinct : l.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt he
    have eq : (⟨i,by simpa [l] using hi⟩ : Fin (A*B)) = ⟨j,by simpa [l] using hj⟩ :=
      finj (by simpa only [l,List.getElem_ofFn] using he)
    exact Nat.ne_of_lt lt (congrArg Fin.val eq)
  let le (a b : Nat) := decide (a≤b)
  let xs := l.mergeSort le
  have perm := List.mergeSort_perm l le
  have sorted : xs.Pairwise (· ≤ ·) := by
    have ht {a b c : Nat} (h : le a b) (k : le b c) : le a c := by
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true k))
    have total (a b : Nat) : le a b || le b a := by
      rcases Nat.le_total a b with h|h <;> simp [le,h]
    simpa only [xs,le,decide_eq_true_eq] using List.pairwise_mergeSort (@ht) total l
  refine ⟨xs,perm.length_eq.trans List.length_ofFn,?_,?_⟩
  · have nd := perm.nodup_iff.mpr distinct
    exact (List.pairwise_and_iff.mpr ⟨sorted,nd⟩).imp (fun h => Nat.lt_of_le_of_ne h.1 h.2)
  · intro n hn
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (perm.mem_iff.mp hn)
    exact good (idx i)
/-- Each sufficiently large dyadic interval contains a strictly increasing
list of integers with the exact minimum. For every positive `d`, the number
of listed integers is at least `X^(3/4 - 1/(4*d))`, expressed integrally. -/
theorem many_minimum_3125 (d : Nat) (hd : 0 < d) :
    ∃ X₀ : Nat, ∀ X ≥ X₀, ∃ xs : List Nat,
      xs.Pairwise (· < ·) ∧ X^(3*d-1) ≤ xs.length^(4*d) ∧
      ∀ n ∈ xs, X<n ∧ n<2*X ∧ n%8=7 ∧ IsLeastSecond n 3125 := by
  obtain ⟨start,classes⟩ := SunBaseNine.Family.eventual_coordinate_classes
  obtain ⟨B,cut⟩ := dyadic_cutoff (12*d) start
  refine ⟨max B (8*(T+2)+16),?_⟩
  intro X large
  have hB := Nat.le_trans (Nat.le_max_left ..) large
  have hT := Nat.le_trans (Nat.le_max_right ..) large
  obtain ⟨E,ready,hit,_,cap⟩ := cut X hB
  obtain ⟨a,b,controls⟩ := classes E ready
  let G := coordinateModulus E
  have hG : 256 ≤ G := modulus_at_least E
  have pos : 0 < G := by omega
  obtain ⟨sx,sy⟩ := grid_inputs hG hd cap
  obtain ⟨v,inj,all⟩ := SunDyadicCoordinates.dyadic_grid T X G a b pos (by omega)
  have grid := SunDyadicCoordinates.grid_card_power X G pos (by omega) sx sy
  have bound := absorb (by omega : 0<X) hG hd cap grid
  obtain ⟨xs,len,strict,spec⟩ := grid_list
    (P:=fun n => X<n ∧ n<2*X ∧ n%8=7 ∧ IsLeastSecond n 3125) v inj (by
      intro i
      obtain ⟨lo,hi,x,y,hx,hy,eq⟩ := all i
      have small : T+x^2+y^2 < 9^E := eq ▸ Nat.lt_trans hi hit
      exact ⟨lo,hi,eq.symm ▸ controls x y hx hy small⟩)
  exact ⟨xs,strict,len.symm ▸ bound,spec⟩

end SunDyadicFamily

#print axioms SunDyadicFamily.dyadic_cutoff
#print axioms SunDyadicFamily.many_minimum_3125
