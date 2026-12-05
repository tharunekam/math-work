import Mathlib

open Finset


namespace Phantom65537

/-- The finite identity needed to bound a row of phantom bottoms. -/
theorem geom_prefix (r : ℚ) (n : ℕ) :
    (1-r) * ∑ j ∈ range n, r^j = 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Arbitrary, possibly sparse finite sets of exponents satisfy the same
geometric-series bound. This formulation does not use an infinite series. -/
theorem geom_subset (s : Finset ℕ) {r : ℚ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (1-r) * ∑ j ∈ s, r^j ≤ 1 := by
  let n := s.sup id + 1
  have hsub : s ⊆ range n := by
    intro j hj
    have h : j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have hsum : ∑ j ∈ s, r^j ≤ ∑ j ∈ range n, r^j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hr j)
  calc
    _ ≤ (1-r) * ∑ j ∈ range n, r^j :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hr1.le)
    _ = 1 - r^n := geom_prefix r n
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr n)

/-- Charge finite, distinctly indexed losses to one geometric progression. -/
theorem geometric_charge {ι : Type*} (s : Finset ι) (index : ι → ℕ)
    (inj : Set.InjOn index (↑s : Set ι)) (loss : ι → ℚ) {c r : ℚ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hr1 : r < 1)
    (bound : ∀ x ∈ s, loss x ≤ c * r^(index x)) :
    (1-r) * ∑ x ∈ s, loss x ≤ c := by
  classical
  have hs : ∑ x ∈ s, loss x ≤ c * ∑ j ∈ s.image index, r^j := by
    rw [sum_image inj, mul_sum]
    exact sum_le_sum bound
  calc
    _ ≤ (1-r) * (c * ∑ j ∈ s.image index, r^j) :=
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr1.le)
    _ = c * ((1-r) * ∑ j ∈ s.image index, r^j) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (geom_subset _ hr hr1) hc
    _ = c := mul_one _

end Phantom65537

open Finset

namespace Phantom65537

/-- For fixed odd part, a finite collection of bottom primes belongs to a
dyadic progression. Its total loss is at most twice the first loss. -/
theorem dyadic_row (s : Finset ℕ) (exp : ℕ → ℕ) {M c : ℚ} (hM : 0 < M)
    (hc : 0 < c) (above : ∀ x ∈ s, M ≤ (x:ℚ)+1)
    (shape : ∀ x ∈ s, (x:ℚ)+1 = c * 2^(exp x)) :
    ∑ x ∈ s, 2/((x:ℚ)+1) ≤ 4/M := by
  classical
  by_cases ne : s.Nonempty
  · let exps := s.image exp
    have he : exps.Nonempty := ne.image exp
    let b := exps.min' he
    have ble (x : ℕ) (hx : x ∈ s) : b ≤ exp x :=
      exps.min'_le _ (mem_image_of_mem _ hx)
    have hmem : b ∈ exps := exps.min'_mem he
    obtain ⟨x₀,hx₀,hb⟩ := mem_image.mp hmem
    have hbase : M ≤ c * 2^b := by
      simpa [shape _ hx₀, hb] using above x₀ hx₀
    have hexp : Set.InjOn (fun x => exp x-b) (↑s : Set ℕ) := by
      intro x hx y hy hxy
      have hb₁ := ble x hx
      have hb₂ := ble y hy
      have ee : exp x = exp y := by
        change exp x - b = exp y - b at hxy
        omega
      have h : (x:ℚ)+1 = (y:ℚ)+1 := by rw [shape x hx,shape y hy,ee]
      exact_mod_cast (add_right_cancel h : (x:ℚ) = y)
    have major (x : ℕ) (hx : x ∈ s) :
        2/((x:ℚ)+1) ≤ (2/(c*2^b))*(1/2:ℚ)^(exp x-b) := by
      apply le_of_eq
      have eqp : (2:ℚ)^(exp x) = 2^b * 2^(exp x-b) := by
        rw [← pow_add, Nat.add_sub_of_le (ble x hx)]
      rw [shape x hx, eqp, div_pow, one_pow]
      ring
    have hc2 : 0 < c*2^b := mul_pos hc (pow_pos (by decide) _)
    have bound := geometric_charge s (fun x => exp x-b) hexp
      (fun x => 2/((x:ℚ)+1)) (le_of_lt (div_pos (by decide) hc2))
      (r := (1/2:ℚ)) (by norm_num) (by norm_num) major
    have hdiv : 2/(c*2^b) ≤ 2/M := (div_le_div_iff₀ hc2 hM).2 (by linarith)
    have h4 : (4:ℚ)/M = 2*(2/M) := by ring
    rw [h4]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, sum_empty]
    exact div_nonneg (by decide) hM.le

end Phantom65537

open Finset

namespace Phantom65537

/-- Bound a finite set of distinctly labelled geometric losses by the rectangle
of all its row and column labels. -/
theorem geom_rectangle {ι : Type*} (s : Finset ι) (i j : ι → ℕ)
    (inj : Set.InjOn (fun x => (i x,j x)) (s : Set ι))
    {r t : ℚ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∑ x ∈ s, r^(i x)*t^(j x) ≤
    (∑ b ∈ s.image i, r^b)*(∑ c ∈ s.image j, t^c) := by
  classical
  let ij := fun x => (i x,j x)
  have hs : s.image ij ⊆ (s.image i) ×ˢ (s.image j) := by
    intro p hp
    rcases mem_image.mp hp with ⟨x,hx,rfl⟩
    exact mem_product.mpr ⟨mem_image_of_mem i hx, mem_image_of_mem j hx⟩
  calc
    _ = ∑ p ∈ s.image ij, r^p.1*t^p.2 := (sum_image (f := fun p => r^p.1*t^p.2) inj).symm
    _ ≤ ∑ p ∈ (s.image i) ×ˢ (s.image j), r^p.1*t^p.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (pow_nonneg hr _) (pow_nonneg ht _))
    _ = _ := by rw [sum_product (s.image i) (s.image j) (fun p => r^p.1*t^p.2), sum_mul_sum]

/-- Every pair in the high-exponent part has b ≥ 1, j ≥ 2. After shifting
both indices, summing over their enclosing rectangle bounds this stratum. -/
theorem phantom_high_weights {ι : Type*} (s : Finset ι) (b j : ι → ℕ)
    (inj : Set.InjOn (fun x => (b x,j x)) (s : Set ι))
    (hb : ∀ x ∈ s, 1 ≤ b x) (hj : ∀ x ∈ s, 2 ≤ j x)
    (z : ℚ) (hz : 2 ≤ z) :
    (∑ x ∈ s, 2 / ((2:ℚ)^(b x)*z^(j x))) ≤ 2/(z*(z-1)) := by
  classical
  let B := fun x => b x - 1
  let J := fun x => j x - 2
  let R := (1/2:ℚ)
  let T := 1/z
  have hzpos : 0 < z := by linarith
  have ht : 0 ≤ T := one_div_nonneg.mpr hzpos.le
  have ht1 : T < 1 := (div_lt_iff₀ hzpos).2 (by linarith)
  have hbi : Set.InjOn (fun x => (B x,J x)) (s : Set ι) := by
    intro x hx y hy eq
    apply inj hx hy
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    dsimp [B,J] at e1 e2
    have h1 := hb x hx; have h2 := hb y hy
    have h3 := hj x hx; have h4 := hj y hy
    exact Prod.ext (by change b x = b y; omega) (by change j x = j y; omega)
  let X := ∑ h ∈ s.image B, R^h
  let Y := ∑ h ∈ s.image J, T^h
  have hx : X ≤ 2 := by
    have h := geom_subset (s.image B) (r:=R) (by norm_num [R]) (by norm_num [R])
    dsimp [X,R] at *
    linarith
  have hy0 : 0 ≤ Y := sum_nonneg (fun _ _ => pow_nonneg ht _)
  have hy : Y ≤ z/(z-1) := by
    have h := geom_subset (s.image J) ht ht1
    change (1-1/z)*Y ≤ 1 at h
    apply (le_div_iff₀ (by linarith : 0 < z-1)).mpr
    have h' := mul_le_mul_of_nonneg_left h hzpos.le
    have e : z*(1-1/z) = z-1 := by field_simp [hzpos.ne']
    calc
      Y*(z-1) = z*((1-1/z)*Y) := by rw [←mul_assoc,e]; ring
      _ ≤ _ := by simpa using h'
  have hrect := geom_rectangle s B J hbi (r:=R) (t:=T) (by norm_num [R]) ht
  change _ ≤ X*Y at hrect
  have hbound : (∑ x ∈ s, R^(B x) * T^(J x)) ≤ 2*(z/(z-1)) :=
    hrect.trans ((mul_le_mul_of_nonneg_right hx hy0).trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
  have heq : ∀ x ∈ s, 2 / ((2:ℚ)^(b x)*z^(j x)) =
      (1/z^2) * (R^(B x)*T^(J x)) := by
    intro x hx
    have e1 : B x + 1 = b x := Nat.sub_add_cancel (hb _ hx)
    have e2 : J x + 2 = j x := Nat.sub_add_cancel (hj _ hx)
    conv_lhs => rw [←e1,←e2,pow_add,pow_add]
    dsimp only [R,T]
    rw [one_div_pow,one_div_pow]
    field_simp [hzpos.ne']
  calc
    _ = (1/z^2) * (∑ x ∈ s, R^(B x)*T^(J x)) := by rw [mul_sum]; exact sum_congr rfl heq
    _ ≤ (1/z^2)*(2*(z/(z-1))) := mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr (sq_nonneg _))
    _ = _ := by field_simp [hzpos.ne', (show 0 < z-1 by linarith).ne']

theorem phantom_high_weights_at_cutoff {z M : ℚ} (hz : 2 ≤ z)
    (hm : 0 < M) (hmz : 2*M ≤ z^2) :
    2/(z*(z-1)) ≤ 4/M := by
  have ha : 0 < z*(z-1) := by apply mul_pos <;> linarith
  apply (div_le_div_iff₀ ha hm).mpr
  nlinarith [sq_nonneg (z-1)]

end Phantom65537

namespace Phantom65537

/-- Bound the first J possible powers of z, using one dyadic row per exponent. -/
theorem low_rows (b j : ℕ → ℕ) {M z : ℚ} (hM : 0 < M) (hz : 0 < z)
    (J : ℕ) (F : Finset ℕ)
    (above : ∀ x ∈ F, M ≤ (x : ℚ) + 1)
    (shape : ∀ x ∈ F, (x : ℚ) + 1 = (2 : ℚ) ^ (b x) * z ^ (j x))
    (low : ∀ x ∈ F, j x < J) :
    ∑ x ∈ F, 2 / ((x : ℚ) + 1) ≤ (J : ℚ) * (4 / M) := by
  classical
  induction J generalizing F with
  | zero =>
    have ee : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have := low x hx
      omega)
    simp [ee]
  | succ J ih =>
    let A := F.filter (fun x => j x = J)
    let B := F.filter (fun x => j x ≠ J)
    have fa (x : ℕ) (hx : x ∈ A) := (mem_filter.mp hx).1
    have fb (x : ℕ) (hx : x ∈ B) := (mem_filter.mp hx).1
    have hA : ∑ x ∈ A, 2 / ((x : ℚ) + 1) ≤ 4 / M := by
      apply dyadic_row A b hM (c := z ^ J) (pow_pos hz J)
      · exact fun x hx => above x (fa x hx)
      · intro x hx
        rw [shape x (fa x hx), (show j x = J from (mem_filter.mp hx).2), mul_comm]
    have hB : ∑ x ∈ B, 2 / ((x : ℚ) + 1) ≤ (J : ℚ) * (4 / M) := by
      apply ih B (fun x hx => above x (fb x hx)) (fun x hx => shape x (fb x hx))
      intro x hx
      have hs := low x (fb x hx)
      have hd : j x ≠ J := (mem_filter.mp hx).2
      omega
    have part : (∑ x ∈ A, 2 / ((x : ℚ) + 1)) +
        ∑ x ∈ B, 2 / ((x : ℚ) + 1) = ∑ x ∈ F, 2 / ((x : ℚ) + 1) :=
      sum_filter_add_sum_filter_not ..
    rw [←part, Nat.cast_succ]
    linarith only [hA,hB]

/-- Shift the geometric rectangle for high z-adic exponents to any threshold. -/
theorem high_rows (b j : ℕ → ℕ) {M z : ℚ} (hm : 0 < M) (hz : 2 ≤ z)
    (t : ℕ) (F : Finset ℕ) (hmz : 2 * M ≤ z ^ (t + 2))
    (shape : ∀ x ∈ F, (x : ℚ) + 1 = (2 : ℚ) ^ (b x) * z ^ (j x))
    (hb : ∀ x ∈ F, 1 ≤ b x) (hj : ∀ x ∈ F, t + 2 ≤ j x) :
    ∑ x ∈ F, 2 / ((x : ℚ) + 1) ≤ 4 / M := by
  classical
  have hz0 : 0 < z := by linarith
  have hp : 0 < z ^ t := pow_pos hz0 _
  have hpos : 0 < z * (z - 1) := mul_pos hz0 (by linarith)
  let k := fun x => j x - t
  have hk : ∀ x ∈ F, 2 ≤ k x := by
    intro x hx
    dsimp only [k]
    have := hj x hx
    omega
  have addk (x : ℕ) (hx : x ∈ F) : k x + t = j x := by
    dsimp only [k]
    have := hj x hx
    omega
  have inj : Set.InjOn (fun x => (b x, k x)) (F : Set ℕ) := by
    intro x hx y hy hxy
    have eb : b x = b y := congrArg Prod.fst hxy
    have ek : k x = k y := congrArg Prod.snd hxy
    have ej : j x = j y := by rw [←addk x hx, ←addk y hy, ek]
    have heq : (x : ℚ) + 1 = (y : ℚ) + 1 := by
      rw [shape x hx, shape y hy, eb, ej]
    exact_mod_cast (add_right_cancel heq : (x : ℚ) = y)
  have scale (x : ℕ) (hx : x ∈ F) :
      (2 / ((x : ℚ) + 1)) * z ^ t = 2 / ((2 : ℚ) ^ (b x) * z ^ (k x)) := by
    rw [shape x hx, ←addk x hx, pow_add]
    have h2 : (2 : ℚ) ^ (b x) ≠ 0 := by positivity
    have hk0 : z ^ (k x) ≠ 0 := (pow_pos hz0 _).ne'
    field_simp [h2,hk0,hp.ne']
  have hsum : (∑ x ∈ F, 2 / ((x : ℚ) + 1)) * z ^ t ≤ 2 / (z * (z - 1)) := by
    rw [sum_mul]
    calc
      _ = ∑ x ∈ F, 2 / ((2 : ℚ) ^ (b x) * z ^ (k x)) := sum_congr rfl scale
      _ ≤ _ := phantom_high_weights F b k inj hb hk z hz
  calc
    _ ≤ (2 / (z * (z - 1))) / z ^ t := (le_div_iff₀ hp).2 hsum
    _ ≤ 4 / M := by
      rw [div_div]
      apply (div_le_div_iff₀ (mul_pos hpos hp) hm).mpr
      have base : z ^ 2 ≤ 4 * (z * (z - 1)) := by nlinarith [sq_nonneg (z - 2)]
      calc
        2 * M ≤ z ^ (t + 2) := hmz
        _ = z ^ 2 * z ^ t := by rw [pow_add]; ring
        _ ≤ (4 * (z * (z - 1))) * z ^ t := mul_le_mul_of_nonneg_right base hp.le
        _ = _ := by ring

/-- Any cutoff up to z^(t+2)/2 is available to the prefix verifier. -/
theorem phantom_rows (F : Finset ℕ) (b j : ℕ → ℕ) {M z : ℚ}
    (hm : 0 < M) (hz : 2 ≤ z) (t : ℕ) (hmz : 2 * M ≤ z ^ (t + 2))
    (above : ∀ x ∈ F, M ≤ (x : ℚ) + 1)
    (shape : ∀ x ∈ F, (x : ℚ) + 1 = (2 : ℚ) ^ (b x) * z ^ (j x))
    (hb : ∀ x ∈ F, 1 ≤ b x) :
    ∑ x ∈ F, 2 / ((x : ℚ) + 1) ≤ (4 * (t : ℚ) + 12) / M := by
  classical
  let A := F.filter (fun x => j x < t + 2)
  let B := F.filter (fun x => ¬j x < t + 2)
  have fa (x : ℕ) (hx : x ∈ A) := (mem_filter.mp hx).1
  have fb (x : ℕ) (hx : x ∈ B) := (mem_filter.mp hx).1
  have a := low_rows b j hm (by linarith : 0 < z) (t + 2) A
    (fun x hx => above x (fa x hx)) (fun x hx => shape x (fa x hx))
    (fun _ hx => (mem_filter.mp hx).2)
  have bnd := high_rows b j hm hz t B hmz (fun x hx => shape x (fb x hx))
    (fun x hx => hb x (fb x hx)) (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
  have part : (∑ x ∈ A, 2 / ((x : ℚ) + 1)) +
        ∑ x ∈ B, 2 / ((x : ℚ) + 1) = ∑ x ∈ F, 2 / ((x : ℚ) + 1) :=
    sum_filter_add_sum_filter_not ..
  rw [←part]
  calc
    _ ≤ ((t + 2 : ℕ) : ℚ) * (4 / M) + 4 / M := add_le_add a bnd
    _ = _ := by push_cast; ring

end Phantom65537

#print axioms Phantom65537.phantom_rows
