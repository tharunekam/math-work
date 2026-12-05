import ExactDoublingObstruction
import Mathlib.Data.Finset.Card

/-! Distinct square-root indices in one dyadic shell have disjoint forward
dyadic orbits. Each initial positive Sidon surplus forces a strict drop on
its own orbit inside an explicit quadratic range. -/

namespace W91.DyadicDropCount

open W91.ExactDoublingObstruction

noncomputable def starts (Y : ℕ) (c : ℕ := 0) : Finset ℕ :=
  (Finset.Ico Y (2*Y)).filter fun m => m+1+c ≤ squareSize m

noncomputable def drops (Y : ℕ) (c : ℕ := 0) : Finset ℕ :=
  (Finset.Ico Y (4*Y^2)).filter fun n => squareSize (2*n)+c < 2*squareSize n

theorem shell_witness (a m c : ℕ) (ha : 1 ≤ a)
    (hm : m < 2*2^a) (hsur : m+1+c ≤ squareSize m) :
    ∃ j < a+2, squareSize (2*(2^j*m))+c < 2*squareSize (2^j*m) := by
  let Y : ℕ := 2^a
  let t : ℕ := 4*Y
  let n : ℕ := t*m
  have hy : 2 ≤ Y := by
    exact (show (2:ℕ)^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha)
  have hsize : n ≤ 4*Y*(2*Y) := Nat.mul_le_mul_left t hm.le
  have hsize' : (n:ℝ) ≤ 4*(Y:ℝ)*(2*(Y:ℝ)) := by exact_mod_cast hsize
  have hsquare : (n:ℝ) ≤ (3*(Y:ℝ))^2 := by nlinarith [sq_nonneg (Y:ℝ)]
  have hsqrt := Real.sqrt_le_sqrt hsquare
  rw [Real.sqrt_sq (show 0 ≤ 3*(Y:ℝ) by positivity)] at hsqrt
  have hu : (squareSize n:ℝ) ≤ (n:ℝ)+Real.sqrt (n:ℝ)+1 :=
    W91.CanonicalLindstrom.square_upper n
  have hy' : (2:ℝ) ≤ Y := by exact_mod_cast hy
  have he : t*(m+1) = n+4*Y := by dsimp [t,n]; ring
  have he' : ((t*(m+1):ℕ):ℝ) = (n:ℝ)+4*(Y:ℝ) := by exact_mod_cast he
  have hend' : (squareSize n:ℝ) < ((t*(m+1):ℕ):ℝ) := by linarith
  have hend : squareSize n < t*(m+1) := by exact_mod_cast hend'
  by_contra! hall
  have iterate (j : ℕ) (hj : j ≤ a+2) :
      2^j*(m+1)+c ≤ squareSize (2^j*m) := by
    induction j with
    | zero => simpa using hsur
    | succ j ih =>
      have prev := Nat.mul_le_mul_left 2 (ih (by omega))
      have step := hall j (by omega)
      have mul (x : ℕ) : 2^(j+1)*x = 2*(2^j*x) := by rw [pow_succ]; ring
      rw [mul (m+1), mul m]
      omega
  have hit := iterate (a+2) le_rfl
  have hpow : (2:ℕ)^(a+2)=t := by dsimp [t,Y]; rw [pow_add]; ring
  rw [hpow] at hit
  change t*(m+1)+c ≤ squareSize n at hit
  omega

private theorem orbits_separate {Y m n j k : ℕ} (hm : Y ≤ m ∧ m < 2*Y)
    (hn : Y ≤ n ∧ n < 2*Y) (he : 2^j*m = 2^k*n) : m = n := by
  have strict (u v x y : ℕ) (hxy : x < 2*y) (huv : u < v) :
      2^u*x < 2^v*y := by
    have hpow : (2:ℕ)^(u+1) ≤ 2^v := Nat.pow_le_pow_right (by decide) huv
    rw [pow_succ] at hpow
    calc
      2^u*x < 2^u*(2*y) := Nat.mul_lt_mul_of_pos_left hxy (by positivity)
      _ = (2^u*2)*y := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right y hpow
  rcases lt_trichotomy j k with hj | rfl | hk
  · have hlt := strict j k m n (by omega) hj
    omega
  · exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  · have hlt := strict k j n m (by omega) hk
    omega

/-- For any c, each surplus of at least c+1 forces its own doubling drop of at least c+1. -/
theorem starts_le_drops (a c : ℕ) (ha : 1 ≤ a) :
    (starts (2^a) c).card ≤ (drops (2^a) c).card := by
  classical
  let Y : ℕ := 2^a
  have hw (m : ℕ) (hm : m ∈ starts Y c) :
      ∃ j < a+2, squareSize (2*(2^j*m))+c < 2*squareSize (2^j*m) := by
    obtain ⟨hr,hs⟩ := Finset.mem_filter.mp hm
    exact shell_witness a m c ha (Finset.mem_Ico.mp hr).2 hs
  let idx (m : ℕ) := if hm : m ∈ starts Y c then (hw m hm).choose else 0
  have spec (m : ℕ) (hm : m ∈ starts Y c) :
      idx m < a+2 ∧ squareSize (2*(2^(idx m)*m))+c < 2*squareSize (2^(idx m)*m) := by
    simpa only [idx, dif_pos hm] using (hw m hm).choose_spec
  apply Finset.card_le_card_of_injOn (fun m => 2^(idx m)*m)
  · intro m hm
    have hr := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    obtain ⟨hj,hd⟩ := spec m hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hd⟩
    · calc
        Y ≤ m := hr.1
        _ = 1*m := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (show 0 < (2:ℕ)^(idx m) by positivity))
    · have hp : (2:ℕ)^(idx m) ≤ 2^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hY : 0 < 2*Y := by dsimp [Y]; positivity
      calc
        2^(idx m)*m ≤ 2^(a+1)*m := Nat.mul_le_mul_right _ hp
        _ = (2*Y)*m := by dsimp [Y]; rw [pow_succ]; ring
        _ < (2*Y)*(2*Y) := Nat.mul_lt_mul_of_pos_left hr.2 hY
        _ = 4*Y^2 := by ring
  · intro m hm n hn he
    exact orbits_separate (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1) he

private theorem squareSize_mono {u v : ℕ} (huv : u ≤ v) : squareSize u ≤ squareSize v := by
  unfold squareSize Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub,hs⟩ := Finset.mem_filter.mp hA
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsub).trans ?_), hs⟩
  intro x hx
  obtain ⟨hmin,hmax⟩ := Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨hmin, hmax.trans (Nat.pow_le_pow_left huv 2)⟩

/-- A single ruler giving surplus r+c yields r distinct drops of magnitude
at least c+1 when the interval of r starting roots fits in a dyadic shell. -/
theorem count_from_one_surplus (a t r c : ℕ) (ha : 1 ≤ a)
    (hlo : 2^a ≤ t) (hhi : t+r ≤ 2*2^a) (hcard : t+r+c ≤ squareSize t) :
    r ≤ (drops (2^a) c).card := by
  have inside : Finset.Ico t (t+r) ⊆ starts (2^a) c := by
    intro m hm
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hm
    have h := hcard.trans (squareSize_mono hl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo.trans hl, lt_of_lt_of_le hh hhi⟩, by omega⟩
  have hsize := Finset.card_le_card inside
  have hcount : (Finset.Ico t (t+r)).card = r := by simp [Nat.card_Ico]
  rw [hcount] at hsize
  exact hsize.trans (starts_le_drops a c ha)

/-- In particular the count of failures dominates every prime in (Y, 2Y]
for the dyadic Y = 2^a. All witnesses are below 4Y². -/
theorem prime_count_le_drops (a : ℕ) (ha : 1 ≤ a) :
    ((Finset.Ioc (2^a) (2*2^a)).filter Nat.Prime).card ≤ (drops (2^a)).card := by
  let Y : ℕ := 2^a
  have hy : 2 ≤ Y := (show (2:ℕ)^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha)
  refine le_trans ?_ (starts_le_drops a 0 ha)
  apply Finset.card_le_card_of_injOn (fun q : ℕ => q-1)
  · intro q hq
    change q-1 ∈ starts Y 0
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp hr
    change Y < q at hl
    change q ≤ 2*Y at hh
    have hpred : q ≤ squareSize (q-1) := by
      simpa only [pow_one] using
        W38.PrimePowerEmptyArc.prime_power_square_predecessor q 1 hp (by decide)
          (show 2 < q^1 by simpa only [pow_one] using (show 2 < q by omega))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro q hq r hr he
    have hq' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hr' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- At least 464 distinct roots from 4096 through 67108863 violate exact doubling. -/
theorem at_least_464_strict_drops : 464 ≤ (drops 4096).card := by
  have h := prime_count_le_drops 12 (by decide)
  have hp : ((Finset.Ioc (2^12) (2*2^12)).filter Nat.Prime).card = 464 := by decide +kernel
  rw [hp] at h
  exact h

end W91.DyadicDropCount
