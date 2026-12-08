import SeedDyadicRows
import SeedSuffixCubic

/-! Compare the actual sorted component with an arbitrary sound numerical update. -/

namespace SeedDyadicWalk

open SeedValuationGrowth (positiveCount)
open SeedSuffixRecurrence (loss)
open SeedDyadicCoefficients (rowC complementC)

/-- Apply an upper-bound update once for each of the remaining positive rows. -/
def iterate (step : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, u => u
  | r+1, u => iterate step r (step (r+1) u)

private theorem walk {rows : List (Nat × Nat)} {A m U W : Nat}
    {P D0 t : Nat} {allowed : Nat → Prop} {sharp step : Nat → Nat → Nat}
    (coefficient : ∀ r b, 0<r → 0<b → 53^(sharp r b+1) ≤
      (53*complementC b-1)*(2*rowC b-1)*2057^(r-1))
    (next : ∀ r w b, 0<r → 0<b → allowed b → b ≤ m/3 → b+loss r ≤ w →
      b+sharp r b ≤ w → 2*P*(2*rowC b-1)*2057^(t-1) ≤ 53^D0+1 → w+b ≤ step r w)
    (sorted : rows.Pairwise (fun a b => a.2 ≤ b.2))
    (form : 53^m+1 = 2*A*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows)
    (facts : ∀ v ∈ rows, v.1%524288=1 ∧ 3*v.2 ≤ m ∧ allowed v.2 ∧
      (0<v.2 → 2*P*(2*rowC v.2-1)*2057^(t-1) ≤ 53^D0+1))
    (dyadic : A%524288=1) (total : U+(rows.map Prod.snd).sum = m) (upper : U ≤ W) :
    m ≤ iterate step (positiveCount (rows.map Prod.snd)) W := by
  induction rows generalizing A U W with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at total
    simpa [positiveCount,iterate,total] using upper
  | cons v rest ih =>
    have hs := List.pairwise_cons.mp sorted
    obtain ⟨res,cap,admiss,marked⟩ := facts v (List.mem_cons_self ..)
    have remainder : 53^m+1 = 2*(A*v.1)*(rest.map Prod.fst).prod := by
      rw [form,List.map_cons,List.prod_cons]; ac_rfl
    have nextres : (A*v.1)%524288=1 := by rw [Nat.mul_mod,dyadic,res]
    have tot : (U+v.2)+(rest.map Prod.snd).sum=m := by simpa [Nat.add_assoc] using total
    have tail (w : Nat) (hw : U+v.2 ≤ w) := ih (W := w) hs.2 remainder (fun w hw => residuals w (List.mem_cons_of_mem _ hw))
      (fun w hw => facts w (List.mem_cons_of_mem _ hw)) nextres tot hw
    by_cases z : v.2 = 0
    · have h := tail W (by simpa [z] using upper)
      simpa [positiveCount,z] using h
    · have minimum : ∀ u ∈ v::rest, v.2 ≤ u.2 := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | h
        · exact Nat.le_refl _
        · exact hs.1 u h
      have head_m : v.2 ≤ m := by omega
      have tailcount : positiveCount (rest.map Prod.snd) = rest.length := by
        unfold positiveCount
        rw [List.filter_eq_self.mpr, List.length_map]
        intro n hn
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
        have := hs.1 w hw
        simp
        omega
      have cnt : positiveCount ((v::rest).map Prod.snd) = rest.length+1 := by
        simp [positiveCount,z] at tailcount ⊢
        omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero z
      have min' : ∀ u ∈ v::rest, k+1 ≤ u.2 := fun u hu => by simpa only [hk] using minimum u hu
      have lt' : k+1 ≤ m := by simpa only [hk] using head_m
      have coarse := SeedSuffixEstimate.suffix (b := k) form residuals min' lt'
        (SeedSuffixRecurrence.loss_le (r := (v::rest).length) (by simp))
      have fine := SeedDyadicRows.suffix hk lt' dyadic form residuals res min'
        (L := sharp (rest.length+1) (k+1)) (by
          simpa using coefficient (rest.length+1) (k+1) (by omega) (by omega))
      simp only [List.length_cons] at coarse
      have hstep := next (rest.length+1) W v.2 (by omega) (by omega) admiss (by omega)
        (by omega) (by simpa only [hk] using (show k+1+sharp (rest.length+1) (k+1) ≤ W by omega))
        (marked (by omega))
      have h := tail _ (Nat.le_trans (Nat.add_le_add_right upper _) hstep)
      rw [tailcount] at h
      simpa only [cnt,iterate] using h

/-- Any numerical update bounding the admissible next row yields an upper
bound for the whole component. The exponent sum and both scalar budgets here
are those of the actual factorization. -/
theorem from_rows {rows : List (Nat × Nat)} {m p P D0 W : Nat}
    {allowed : Nat → Prop} {sharp : Nat → Nat → Nat} {step : Nat → Nat → Nat → Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p)
    (row : ∀ v ∈ rows, v.1%524288=1 ∧ allowed v.2)
    (boundD : m-(rows.map Prod.snd).sum ≤ D0) (initial : m-(rows.map Prod.snd).sum ≤ W)
    (coefficient : ∀ r b, 0<r → 0<b → 53^(sharp r b+1) ≤
      (53*complementC b-1)*(2*rowC b-1)*2057^(r-1))
    (next : ∀ t r w b, 0<r → 0<b → allowed b → b ≤ m/3 → b+loss r ≤ w →
      b+sharp r b ≤ w → 2*P*(2*rowC b-1)*2057^(t-1) ≤ 53^D0+1 → w+b ≤ step t r w) :
    ∃ t, m ≤ iterate (step t) t W ∧
      2*P*2057^t ≤ 53^(m-(rows.map Prod.snd).sum)+1 ∧ (rows.map Prod.snd).sum ≤ m := by
  obtain ⟨ys, perm, order, budget, sum_le⟩ :=
    SeedSuffixCubic.prepare factorization residuals marked lower
  let t := positiveCount (ys.map Prod.snd)
  have zero : 0 ∈ ys.map Prod.snd :=
    List.mem_map.mpr ⟨(p,0), perm.mem_iff.mpr marked, rfl⟩
  have count := SeedValuationGrowth.count_le_pred_length zero
  rw [List.length_map,perm.length_eq] at count
  have prods := (perm.map Prod.fst).prod_nat
  have sums := (perm.map Prod.snd).sum_nat
  refine ⟨t, ?_, budget, sum_le⟩
  apply walk (rows := ys) (A := 1) (U := m-(rows.map Prod.snd).sum) coefficient (next t) order
  · simpa [prods] using factorization
  · exact fun v hv => residuals v (perm.mem_iff.mp hv)
  · intro v hy
    have hv := perm.mem_iff.mp hy
    obtain ⟨res,admiss⟩ := row v hv
    refine ⟨res,SeedSuffixCubic.row_cap factorization residuals hv,admiss,fun hpos => ?_⟩
    have h := SeedDyadicRows.row_budget factorization residuals marked lower count sum_le hv hpos res
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<53) boundD) 1)
  · decide
  · omega
  · exact initial

end SeedDyadicWalk

