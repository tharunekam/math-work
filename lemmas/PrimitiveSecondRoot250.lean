import lemmas.PrimitiveFinite
import lemmas.PrimitiveBinaryNorm

/-!
For a strictly increasing sequence of primitive inputs the least possible
second restricted root is exactly 250. The congruence certificate uses the
quadratic residue mask from W105 and the branch's odd valuation descent.
-/

namespace SunSecondRoot250
open SunPrimitiveFinite PrimitiveSelector

private def start : Nat := 109810645343927224929056719877660922423303817
private def step : Nat := 4*110300353587920274774469290986141828617197282

def value (t : Nat) : Nat := 62550+(start+step*t)^2


private theorem periodic (t p : Nat) (hd : p ∣ step) : value t % p = value 0 % p := by
  have h0 : step*t % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_mul_right _ _))
  have hx : (start+step*t)%p = start%p := by rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod]
  simp only [value, Nat.mul_zero, Nat.add_zero]
  rw [Nat.add_mod, Nat.pow_mod, hx, ← Nat.pow_mod, ← Nat.add_mod]

private theorem mod_diff {a b p : Nat} (hp : 0 < p) (h : (a+b)%p = a%p) :
    b%p = 0 := by
  rw [Nat.add_mod] at h
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  by_cases hsum : a%p + b%p < p
  · rw [Nat.mod_eq_of_lt hsum] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem blocker {f q mask : Nat} (hcert : validMask q mask = true)
    (hm : q*q ∣ step) (h1 : value 0 % q = f % q) (h2 : value 0 % (q*q) ≠ f % (q*q))
    (t x y : Nat) : value t ≠ f+(x^2+y^2) := by
  intro he
  have hq := of_decide_eq_true (Bool.and_eq_true_iff.mp hcert).1
  have hsmall := (periodic t q (Nat.dvd_trans (Nat.dvd_mul_right _ _) hm)).trans h1
  rw [he] at hsmall
  have hd := mod_diff hq hsmall
  have hlarge := periodic t (q*q) hm
  have hn : (x^2+y^2)%(q*q) ≠ 0 := by
    intro hz
    rw [he, Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod] at hlarge
    exact h2 hlarge.symm
  exact excludesNorm hcert hd hn x y rfl

private theorem norm81 (x y : Nat) (hd : 3 ∣ x^2+y^2) :
    9 ∣ x^2+y^2 ∧ (27 ∣ x^2+y^2 → 81 ∣ x^2+y^2) := by
  have coords (a b : Nat) (h : 3 ∣ a^2+b^2) : 3 ∣ a ∧ 3 ∣ b :=
    dvd_coords (p := 3) (mask := 3) (by decide) (Nat.mod_eq_zero_of_dvd h)
  exact ⟨binaryNormEvenStep (q := 3) (by decide) coords 0 x y hd,
         binaryNormEvenStep (q := 3) (by decide) coords 1 x y⟩

private theorem square8 (z : Nat) :
    z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
  have table : ∀ u : Fin 8, u.val ^ 2 % 8 = 0 ∨ u.val ^ 2 % 8 = 1 ∨
      u.val ^ 2 % 8 = 4 := by decide
  simpa only [← Nat.pow_mod] using table ⟨z % 8, Nat.mod_lt _ (by decide)⟩

private theorem three8 (x y z : Nat) : (x^2+y^2+z^2)%8 ≠ 7 := by
  have hx := square8 x
  have hy := square8 y
  have hz := square8 z
  omega

private theorem exponentSmall {a w x y z : Nat} (hn : ((2^a*w)^2+x^2+y^2+z^2)%8=7) :
    a≤1 := by
  apply Classical.byContradiction
  intro ha
  have ha' : 2≤a := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha'
  have hd : 8 ∣ (2^(2+j)*w)^2 := by
    refine ⟨2*(2^j*w)^2, ?_⟩
    simp only [Nat.pow_add, Nat.mul_pow]
    rw [← Nat.mul_assoc 8 2, show (2^2)^2 = (16 : Nat) by decide, show 8*2 = (16 : Nat) by decide]
    ac_rfl
  have h := three8 x y z
  omega

set_option maxRecDepth 5000
private theorem mask7 : validMask 7 23 = true := by decide +kernel
private theorem mask11 : validMask 11 571 = true := by decide +kernel
private theorem mask19 : validMask 19 199411 = true := by decide +kernel
private theorem mask23 : validMask 23 340831 = true := by decide +kernel
private theorem mask31 : validMask 31 303908791 = true := by decide +kernel
private theorem mask43 : validMask 43 3678700564051 = true := by decide +kernel
private theorem mask47 : validMask 47 4626135339999 = true := by decide +kernel
private theorem mask59 : validMask 59 156326468341437115 = true := by decide +kernel
private theorem mask67 : validMask 67 61808106872519771731 = true := by decide +kernel
private theorem mask71 : validMask 71 20052041432995567487 = true := by decide +kernel
private theorem mask79 : validMask 79 89932533647391829339959 = true := by decide +kernel
private theorem mask127 : validMask 127 30790515292689894969866990722818747159 = true := by decide +kernel
private theorem mask139 : validMask 139 264983527547230301571683161851591864167155 = true := by decide +kernel

private theorem finiteOffset {r s : Nat} (hr : r=1 ∨ r=2 ∨ r=3 ∨ r=6)
    (hs : s=1 ∨ s=2 ∨ s=5 ∨ s=10 ∨ s=25 ∨ s=50 ∨ s=125) (t x y : Nat) :
    value t ≠ (r^2+s^2)+(x^2+y^2) := by
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact blocker mask19 (by decide) (by decide) (by decide) t x y
  · exact blocker mask7 (by decide) (by decide) (by decide) t x y
  · exact blocker mask11 (by decide) (by decide) (by decide) t x y
  · exact blocker mask31 (by decide) (by decide) (by decide) t x y
  · exact blocker mask59 (by decide) (by decide) (by decide) t x y
  · exact blocker mask11 (by decide) (by decide) (by decide) t x y
  · exact blocker mask79 (by decide) (by decide) (by decide) t x y
  · exact blocker mask7 (by decide) (by decide) (by decide) t x y
  · exact blocker mask31 (by decide) (by decide) (by decide) t x y
  · exact blocker mask43 (by decide) (by decide) (by decide) t x y
  · exact blocker mask47 (by decide) (by decide) (by decide) t x y
  · exact blocker mask19 (by decide) (by decide) (by decide) t x y
  · exact blocker mask7 (by decide) (by decide) (by decide) t x y
  · exact blocker mask7 (by decide) (by decide) (by decide) t x y
  · exact blocker mask47 (by decide) (by decide) (by decide) t x y
  · exact blocker mask127 (by decide) (by decide) (by decide) t x y
  · exact blocker mask139 (by decide) (by decide) (by decide) t x y
  · exact blocker mask23 (by decide) (by decide) (by decide) t x y
  · exact blocker mask67 (by decide) (by decide) (by decide) t x y
  · exact blocker mask71 (by decide) (by decide) (by decide) t x y
  · exact blocker mask23 (by decide) (by decide) (by decide) t x y
  · exact blocker mask11 (by decide) (by decide) (by decide) t x y
  · exact blocker mask7 (by decide) (by decide) (by decide) t x y
  · exact blocker mask7 (by decide) (by decide) (by decide) t x y
  · exact blocker mask11 (by decide) (by decide) (by decide) t x y
  · exact blocker mask23 (by decide) (by decide) (by decide) t x y
  · exact blocker mask139 (by decide) (by decide) (by decide) t x y
  · exact blocker mask47 (by decide) (by decide) (by decide) t x y

/-- Every admissible representation of the parametrized input uses a second root at least 250. -/
theorem lower_bound (t a b c d x y : Nat)
    (he : value t = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2) : 250 ≤ 2^c*5^d := by
  apply Classical.byContradiction
  intro hh
  have hsBound : 2^c*5^d < 250 := by omega
  have hn8 : value t % 8 = 7 :=
    (periodic t 8 (by decide)).trans (by decide)
  have hn81 : value t % 81 = 31 :=
    (periodic t 81 (by decide)).trans (by decide)
  have ha : a≤1 := exponentSmall (he ▸ hn8)
  have hc : c≤1 := exponentSmall (w := 5^d) (x := 2^a*3^b) (y := x) (z := y)
    (by rw [(show (2^c*5^d)^2+(2^a*3^b)^2 = (2^a*3^b)^2+(2^c*5^d)^2 from Nat.add_comm ..), ← he]; exact hn8)
  have hd : d≤3 := by
    apply Classical.byContradiction
    intro hx
    have h : 4 ≤ d := by omega
    have h1 : 5^4 ≤ 5^d := Nat.pow_le_pow_right (by decide) h
    have h2 : 0<2^c := Nat.pow_pos (by decide)
    have h3 := Nat.le_mul_of_pos_left (5^d) h2
    omega
  have hs : (2^c*5^d)=1 ∨ (2^c*5^d)=2 ∨ (2^c*5^d)=5 ∨ (2^c*5^d)=10 ∨
      (2^c*5^d)=25 ∨ (2^c*5^d)=50 ∨ (2^c*5^d)=125 := by
    have hr : c=0 ∨ c=1 := by omega
    have ht : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases hr with rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> first | decide | omega
  have hb : b≤1 := by
    apply Classical.byContradiction
    intro hhg
    have hg : 2≤b := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hg
    have hw : 81 ∣ (2^a*3^(2+j))^2 := ⟨(2^a*3^j)^2, by simp only [Nat.pow_add, Nat.mul_pow, show (3^2)^2 = (81 : Nat) by decide]; ac_rfl⟩
    have h3 : 3 ∣ x^2+y^2 := by rcases hs with h|h|h|h|h|h|h <;> rw [h] at he <;> omega
    obtain ⟨h9,h27⟩ := norm81 x y h3
    rcases hs with h|h|h|h|h|h|h <;> rw [h] at he <;> omega
  have hr : (2^a*3^b)=1 ∨ (2^a*3^b)=2 ∨ (2^a*3^b)=3 ∨ (2^a*3^b)=6 := by
    have hA : a=0 ∨ a=1 := by omega
    have hB : b=0 ∨ b=1 := by omega
    rcases hA with rfl|rfl <;> rcases hB with rfl|rfl <;> decide
  exact finiteOffset hr hs t x y (by omega)

/-- The lower bound is attained at every member of the family. -/
theorem attained (t : Nat) :
    value t = (2^0*3^0)^2+(2^1*5^3)^2+7^2+(start+step*t)^2 := by rfl

/-- A single theorem states exact attainment and the universal lower bound. -/
theorem least_second_root (t : Nat) :
    (∃ a b c d x y : Nat, value t = (2^a*3^b)^2+(2^c*5^d)^2+x^2+y^2 ∧ 2^c*5^d = 250)
    ∧ (∀ a b c d x y : Nat, value t = (2^a*3^b)^2+(2^c*5^d)^2+x^2+y^2 → 250 ≤ 2^c*5^d) :=
  ⟨⟨0, 0, 1, 3, 7, start+step*t, attained t, rfl⟩, lower_bound t⟩

theorem strictly_increasing {i j : Nat} (hij : i<j) : value i<value j := by
  unfold value
  have hs : 0<step := by decide
  have hlt := Nat.add_lt_add_left ((Nat.mul_lt_mul_left hs).mpr hij) start
  exact Nat.add_lt_add_left (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)) _

/-- The odd three-adic valuation cutoff alone cannot bound the first
exponent for every second root through 250. At some admissible root in
this range the difference is divisible by 9 but not by 27. -/
theorem cutoff_limit (n : Nat) (hn : n%3 = 1) :
    ∃ s : Nat, (s=1 ∨ s=2 ∨ s=5 ∨ s=10 ∨ s=50 ∨ s=250) ∧
      n%9=s^2%9 ∧ n%27≠s^2%27 := by
  have he := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)
  have hsmall := Nat.mod_lt n (by decide : 0 < 9)
  have h9 : n%9=1 ∨ n%9=4 ∨ n%9=7 := by omega
  rcases h9 with h|h|h
  · by_cases k : n%27=1
    · exact ⟨10, by decide, h, by omega⟩
    · exact ⟨1, by decide, h, k⟩
  · by_cases k : n%27=4
    · exact ⟨250, by decide, h, by omega⟩
    · exact ⟨2, by decide, h, k⟩
  · by_cases k : n%27=25
    · exact ⟨50, by decide, h, by omega⟩
    · exact ⟨5, by decide, h, k⟩

#print axioms cutoff_limit
#print axioms least_second_root
#print axioms lower_bound
#print axioms attained
#print axioms strictly_increasing

end SunSecondRoot250
