import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.GCD
import FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset

/-! Exact interval product to LCM defect, and its specialization to five terms. -/

namespace JSP550Defect

open Finset

private theorem gcd_lcm_distrib {t a b : ℕ} (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    t.gcd (a.lcm b) = (t.gcd a).lcm (t.gcd b) := by
  have hta := Nat.gcd_ne_zero_left (n := a) ht
  have htb := Nat.gcd_ne_zero_left (n := b) ht
  apply Nat.eq_of_factorization_eq' (Nat.gcd_ne_zero_left ht) (Nat.lcm_ne_zero hta htb)
  rw [Nat.factorization_gcd ht (Nat.lcm_ne_zero ha hb), Nat.factorization_lcm ha hb,
    Nat.factorization_lcm hta htb, Nat.factorization_gcd ht ha, Nat.factorization_gcd ht hb]
  ext p
  change min _ (max _ _) = max (min _ _) (min _ _)
  omega

private theorem gcd_finset_lcm {t : ℕ} (ht : t ≠ 0) (s : Finset ℕ)
    (hs : ∀ j ∈ s, j ≠ 0) :
    t.gcd (s.lcm id) = s.lcm (Nat.gcd t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haz : a ≠ 0 := hs a (mem_insert_self _ _)
    have hsz : ∀ j ∈ s, j ≠ 0 := fun j hj => hs j (mem_insert_of_mem hj)
    rw [lcm_insert, lcm_insert]
    change t.gcd (a.lcm (s.lcm id)) = (t.gcd a).lcm (s.lcm (Nat.gcd t))
    have hpos : s.lcm id ≠ 0 := lcm_ne_zero_iff.mpr hsz
    rw [gcd_lcm_distrib ht haz hpos, ih hsz]

/-- Reflecting the preceding interval about the new endpoint replaces it by
the offsets from 1 through k. This keeps every gcd with that endpoint. -/
theorem endpoint_gcd (n k : ℕ) :
    (n+k+1).gcd (lcmInterval n k) = (n+k+1).gcd (lcmInterval 0 k) := by
  let t := n+k+1
  have ht : t ≠ 0 := by dsimp [t]; omega
  have hreflect : Ioc n (n+k) = (Ioc 0 k).image (fun j => t-j) := by
    ext j
    simp only [mem_Ioc, mem_image]
    constructor
    · intro hj
      refine ⟨t-j, ⟨?_, ?_⟩, ?_⟩ <;> dsimp [t] <;> omega
    · rintro ⟨u, hu, rfl⟩
      dsimp [t]
      omega
  change t.gcd ((Ioc n (n+k)).lcm id) = t.gcd ((Ioc 0 (0+k)).lcm id)
  rw [zero_add]
  rw [gcd_finset_lcm ht _ (by intro j hj; have := mem_Ioc.mp hj; omega),
      gcd_finset_lcm ht _ (by intro j hj; have := mem_Ioc.mp hj; omega)]
  rw [hreflect, lcm_image]
  apply lcm_congr rfl
  intro j hj
  have hjk := (mem_Ioc.mp hj).2
  exact Nat.gcd_self_sub_right (by dsimp [t]; omega)

private theorem lcmInterval_succ (n k : ℕ) :
    lcmInterval n (k+1) = (n+k+1).lcm (lcmInterval n k) := by
  have h : Ioc n (n+(k+1)) = insert (n+k+1) (Ioc n (n+k)) := by
    ext j
    simp only [mem_Ioc, mem_insert]
    omega
  unfold lcmInterval
  rw [h, lcm_insert]
  rfl

def blockProduct (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (n+k+1) * blockProduct n k

def blockDefect (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (n+k+1).gcd (lcmInterval 0 k) * blockDefect n k

/-- The factor relating an interval product and its LCM is an explicit product
of gcds with fixed offset LCMs. This holds at every length and every start. -/
theorem blockProduct_eq (n k : ℕ) :
    blockProduct n k = blockDefect n k * lcmInterval n k := by
  induction k with
  | zero => simp [blockProduct, blockDefect, lcmInterval]
  | succ k ih =>
    rw [blockProduct, blockDefect, ih, lcmInterval_succ, ← endpoint_gcd]
    calc
      _ = ((n+k+1) * lcmInterval n k) * blockDefect n k := by ac_rfl
      _ = _ := by rw [← Nat.gcd_mul_lcm (n+k+1) (lcmInterval n k)]; ac_rfl

theorem five_defect (n : ℕ) :
    blockDefect n 5 = (n+5).gcd 12 * (n+4).gcd 6 * (n+3).gcd 2 := by
  have h4 : lcmInterval (0:ℕ) 4 = 12 := by decide
  have h3 : lcmInterval (0:ℕ) 3 = 6 := by decide
  have h2 : lcmInterval (0:ℕ) 2 = 2 := by decide
  have h1 : lcmInterval (0:ℕ) 1 = 1 := by decide
  have h0 : lcmInterval (0:ℕ) 0 = 1 := by decide
  simp [blockDefect, h4, h3, h2, h1, h0, Nat.mul_assoc]

private theorem gcd_mod_period (n i d T : ℕ) (hd : d ∣ T) :
    (n+i).gcd d = (n%T+i).gcd d := by
  have h : (n+i)%d = (n%T+i)%d := by
    rw [Nat.add_mod n i d, Nat.add_mod (n%T) i d, Nat.mod_mod_of_dvd n hd]
  rw [Nat.gcd_comm (n+i) d, Nat.gcd_comm (n%T+i) d,
    Nat.gcd_rec d (n+i), Nat.gcd_rec d (n%T+i), h]

theorem five_defect_values (n : ℕ) :
    blockDefect n 5 = 2 ∨ blockDefect n 5 = 4 ∨ blockDefect n 5 = 6 ∨
    blockDefect n 5 = 8 ∨ blockDefect n 5 = 12 ∨ blockDefect n 5 = 24 := by
  simp only [five_defect, gcd_mod_period n 5 12 12 (by decide),
    gcd_mod_period n 4 6 12 (by decide), gcd_mod_period n 3 2 12 (by decide)]
  have hr := Nat.mod_lt n (by decide : 0 < 12)
  generalize n % 12 = r at *
  interval_cases r <;> decide

private theorem blockProduct_pos (n k : ℕ) : 0 < blockProduct n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (by omega) ih

private theorem blockProduct_mono (k : ℕ) : Monotone (fun n => blockProduct n k) := by
  induction k with
  | zero => intro a b h; exact le_rfl
  | succ k ih =>
    intro a b hab
    exact Nat.mul_le_mul (by omega : a+k+1 ≤ b+k+1) (ih hab)

theorem blockProduct_strict (n m k : ℕ) (hnm : n < m) :
    blockProduct n (k+1) < blockProduct m (k+1) := by
  exact Nat.mul_lt_mul_of_lt_of_le (by omega : n+k+1 < m+k+1)
    (blockProduct_mono k hnm.le) (blockProduct_pos m k)

/-- Every equal-LCM pair of five-term blocks in increasing order gives one
of exactly seven necessary product equations. Disjointness is unnecessary. -/
theorem five_collision_equations {n m : ℕ} (hnm : n < m)
    (h : lcmInterval m 5 = lcmInterval n 5) :
    blockProduct m 5 = 2 * blockProduct n 5 ∨
    blockProduct m 5 = 3 * blockProduct n 5 ∨
    blockProduct m 5 = 4 * blockProduct n 5 ∨
    blockProduct m 5 = 6 * blockProduct n 5 ∨
    blockProduct m 5 = 12 * blockProduct n 5 ∨
    2 * blockProduct m 5 = 3 * blockProduct n 5 ∨
    3 * blockProduct m 5 = 4 * blockProduct n 5 := by
  have hn := blockProduct_eq n 5
  have hm := blockProduct_eq m 5
  rw [h] at hm
  have hlt : blockProduct n 5 < blockProduct m 5 := blockProduct_strict n m 4 hnm
  rcases five_defect_values n with hn' | hn' | hn' | hn' | hn' | hn' <;>
    rcases five_defect_values m with hm' | hm' | hm' | hm' | hm' | hm' <;>
    rw [hn'] at hn <;> rw [hm'] at hm <;> omega

#print axioms endpoint_gcd
#print axioms blockProduct_eq
#print axioms five_defect
#print axioms five_defect_values
#print axioms five_collision_equations

end JSP550Defect
