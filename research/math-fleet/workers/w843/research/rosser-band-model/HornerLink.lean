import HornerBound
import HornerCertificate

namespace Fleet687.Rosser.HornerBound

private theorem weight_step (a b i : ℕ) (bp : 0<b) :
    (((a:ℝ)/b)^i / (i.factorial : ℝ))*((a:ℝ)/(b*(i+1):ℕ)) =
      ((a:ℝ)/b)^(i+1) / ((i+1).factorial : ℝ) := by
  have bn := (Nat.cast_pos.mpr bp : (0:ℝ)<b).ne'
  have fn := (Nat.cast_pos.mpr (Nat.factorial_pos i) : (0:ℝ)<i.factorial).ne'
  have sn : (i:ℝ)+1≠0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  field_simp [bn,fn,sn] <;> ring

private theorem weightedTail_sum (w f : ℕ → ℝ) (i n : ℕ) :
    weightedTail w f i n =
      w (i+n)+∑ k ∈ Finset.range n, w (i+k)*f (i+k) := by
  induction n generalizing i with
  | zero => simp [weightedTail]
  | succ n ih =>
    rw [weightedTail,ih,Finset.sum_range_succ']
    have index (k : ℕ) : i+1+k=i+(k+1) := by omega
    simp only [index,Nat.add_zero]
    ring

/-- The real polynomial used in the band recursion has exactly the nested
Horner expression used in the integer checker. -/
theorem factorial_as_horner (a b r : ℕ) (bp : 0<b) (f : ℕ → ℝ) :
    ((a:ℝ)/b)^r/r.factorial +
        ∑ k ∈ Finset.range r, (((a:ℝ)/b)^k/k.factorial)*f k =
      exactTail a b f 0 r := by
  let w (i : ℕ) := ((a:ℝ)/b)^i/i.factorial
  have eq := expand a b w f (weight_step a b · bp) 0 r
  rw [weightedTail_sum] at eq
  simpa only [w,Nat.zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] using eq.symm

/-- One complete rational-band update, including the division by the band's
positive remaining-density bound, is dominated by the actual integer cell. -/
theorem full_integer_update (a b Q r : ℕ) (gap : a<b) (qp : 0<Q)
    (f : ℕ → ℝ) (g : ℕ → ℕ) (majorant : ∀ i, f i≤(g i:ℝ)/Q) :
    ((((a:ℝ)/b)^r/r.factorial +
       ∑ k ∈ Finset.range r, (((a:ℝ)/b)^k/k.factorial)*f k) * (1/(1-(a:ℝ)/b))) ≤
      (ceilRatio (integerTail a b Q g 0 r*b) (b-a) : ℝ)/Q := by
  have bp : 0<b := by omega
  have bn := (Nat.cast_pos.mpr bp : (0:ℝ)<b).ne'
  have diff : (b:ℝ)-(a:ℝ)≠0 := by exact ne_of_gt (sub_pos.mpr (by exact_mod_cast gap))
  have ratio : (1:ℝ)/(1-(a:ℝ)/b) = (b:ℝ)/(b-a:ℕ) := by
    rw [Nat.cast_sub gap.le]
    field_simp [bn,diff] <;> ring
  rw [factorial_as_horner a b r bp f,ratio]
  exact scaled_step (integerTail a b Q g 0 r) b (b-a) Q (Nat.sub_pos_of_lt gap)
    (nested_rounds_up a b Q f g bp qp majorant 0 r)

/-- The reverse-offset array fold in the stock-kernel certificate computes
the same natural ceiling recurrence as the mathematical recursive definition. -/
theorem integerTail_as_fold (a b Q : ℕ) (g : ℕ → ℕ) (i n : ℕ) :
    integerTail a b Q g i n =
      (List.range n).foldl (fun value offset =>
        let k := i+n-1-offset
        g k + ceilRatio (value*a) (b*(k+1))) Q := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,integerTail,ih (i+1)]
    have same : i+1+n=i+(n+1) := by omega
    have last : i+(n+1)-1-n=i := by omega
    simp only [same,last]

theorem original_cell (D Q j index : ℕ) (previous : Array Nat) :
    Horner.cell D Q j previous index =
      ceilRatio (integerTail 139 (125*j) Q
        (fun k => previous[2*min D (index/2+k*(j+1))+(index%2+k)%2]!)
        0 (Horner.firstRank D (j+1) (index%2) (index/2))*(125*j)) (125*j-139) := by
  unfold Horner.cell
  rw [integerTail_as_fold]
  simp only [Nat.zero_add,ceilRatio,Horner.ceiling,Nat.mul_comm 139]

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.factorial_as_horner
#print axioms Fleet687.Rosser.HornerBound.full_integer_update
#print axioms Fleet687.Rosser.HornerBound.integerTail_as_fold
#print axioms Fleet687.Rosser.HornerBound.original_cell
