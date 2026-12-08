import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2
import Mathlib

/-! A complementary divisor search in the exceptional composite case.
The sixteen checked polynomial triples implement the modulo-17 part of Stewart's progression
cover directly from the allowed ancestor. Four further arithmetic progressions coming from
the prime pair 193 and 199 form the first new obligation. In the residual progression, the
smallest unit denominator x leaves (5x-p)/(px). Two complementary divisors of (px)^2
with the specified divisibility recover the other two denominators.
-/

/- A self-contained certificate for the sixteen nonexceptional lifts modulo 17.
   One line checks each polynomial identity coefficient by coefficient. -/
namespace SierpinskiResidue17

def add : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def mul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

def valid (r : Nat) (x y z : List Nat) : Bool :=
  decide (0 < x.headD 0 ∧ 0 < y.headD 0 ∧ 0 < z.headD 0) &&
    decide (mul [5] (mul x (mul y z)) = mul [r, 278460] (add (mul y z) (add (mul x z) (mul x y))))

theorem class1 : valid 16381 [3283, 55692] [1582406, 53731314, 456117480] [3703056098, 188687061342, 3204811733760, 18144353354400] = true := by decide +kernel
theorem class2 : valid 32761 [6562, 55692] [4388820, 74551932, 316599192] [12664747380, 215294077908, 914971664880] = true := by decide +kernel
theorem class3 : valid 49141 [9852, 55692] [4068876, 46054476, 130319280] [33324772586, 566030369346, 3204724854240, 6048117784800] = true := by decide +kernel
theorem class4 : valid 65521 [13107, 55692] [61341882, 521340768, 1107713880] [20253522211454, 344267325036960, 2194434057442536, 6216800975723520, 6604544621001600] = true := by decide +kernel
theorem class5 : valid 81901 [16387, 55692] [39476282, 268371558, 456117480] [646897833134, 6596317818090, 22420545952896, 25402094696160] = true := by decide +kernel
theorem class6 : valid 98281 [19663, 55692] [56838215, 322024248, 456117480] [15691401553037735, 177803324553195432, 755525768823411768, 1426842916824648960, 1010495327013244800] = true := by decide +kernel
theorem class7 : valid 114661 [22939, 55692] [77359079, 375685128, 456117480] [29067217283606663, 282322938729063960, 1028300719412119608, 1664606523180706560, 1010495327013244800] = true := by decide +kernel
theorem class8 : valid 131041 [26214, 55692] [118465692, 503419644, 534820104] [1026870298332, 4364165408148, 4636890301680] = true := by decide +kernel
theorem class9 : valid 147421 [29508, 55692] [36560408, 138051108, 130319280] [269706129816, 1527433584300, 2883450905244, 1814435335440] = true := by decide +kernel
theorem class10 : valid 163801 [32946, 55692] [5809478, 19696404, 16694496] [75126182043, 255427403868, 217111920480] = true := by decide +kernel
theorem class11 : valid 180181 [36040, 55692] [343785560, 1062547668, 821011464] [58437383006, 180623580228, 139571948880] = true := by decide +kernel
theorem class12 : valid 196561 [39372, 55692] [25885932, 73287396, 51872184] [224090154294, 634918817988, 449731835280] = true := by decide +kernel
theorem class13 : valid 212941 [42595, 55692] [266772485, 697652046, 456117480] [56806799728385, 222844190500386, 291394301037840, 127010473480800] = true := by decide +kernel
theorem class14 : valid 229321 [45866, 55692] [1168671076, 2838132752, 1723110480] [4556013936929732, 16596617006953984, 20152681696602000, 8156894852433600] = true := by decide +kernel
theorem class15 : valid 245701 [57812, 65520] [491402, 556920] [982804, 1113840] = true := by decide +kernel
theorem class16 : valid 262081 [52428, 55692] [232968444, 495000324, 262938312] [673127267914, 1430389930788, 759891721680] = true := by decide +kernel

def eval (p : List Nat) (t : Nat) : Nat :=
  match p with
  | [] => 0
  | a :: ps => a + t * eval ps t

theorem eval_add (p q : List Nat) (t : Nat) : eval (add p q) t = eval p t + eval q t := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a ps ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b qs =>
      simp [add, eval, ih, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

theorem eval_scale (a t : Nat) (p : List Nat) : eval (p.map (a * ·)) t = a * eval p t := by
  induction p with
  | nil => simp [eval]
  | cons b ps ih =>
    simp [eval, ih, Nat.mul_add, Nat.mul_left_comm]

theorem eval_mul (p q : List Nat) (t : Nat) : eval (mul p q) t = eval p t * eval q t := by
  induction p with
  | nil => simp [mul, eval]
  | cons a ps ih =>
    simp [mul, eval_add, eval_scale, eval, ih, Nat.add_mul, Nat.mul_assoc]

theorem eval_pos (p : List Nat) (t : Nat) (h : 0 < p.headD 0) : 0 < eval p t := by
  cases p with
  | nil => simp at h
  | cons a ps =>
    have h' : 0 < a := by simpa using h
    exact Nat.lt_of_lt_of_le h' (Nat.le_add_right _ _)

def Decomposes (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5*x*y*z = n * (y*z+x*z+x*y)

theorem build (r t : Nat) (x y z : List Nat) (h : valid r x y z = true) :
    Decomposes (278460 * t + r) := by
  have hg := Bool.and_eq_true_iff.mp h
  have hp : 0 < x.headD 0 ∧ 0 < y.headD 0 ∧ 0 < z.headD 0 := of_decide_eq_true hg.1
  have eq : mul [5] (mul x (mul y z)) = mul [r, 278460] (add (mul y z) (add (mul x z) (mul x y))) :=
    of_decide_eq_true hg.2
  refine ⟨eval x t, eval y t, eval z t, eval_pos _ _ hp.1, eval_pos _ _ hp.2.1,
    eval_pos _ _ hp.2.2, ?_⟩
  have eq' := congrArg (fun a => eval a t) eq
  have h5 : eval [5] t = 5 := by simp [eval]
  have hr : eval [r, 278460] t = 278460*t+r := by simp [eval, Nat.add_comm, Nat.mul_comm]
  simpa only [eval_mul, eval_add, h5, hr, Nat.mul_assoc, Nat.add_assoc] using eq'

private theorem residue_formula (p : Nat) (h : p % 16380 = 1) :
    p = 278460 * (p/16380/17) + 16380 * (p/16380%17) + 1 := by
  let k := p / 16380
  let t := k / 17
  calc
    p = 16380 * k + 1 := by
      have hm := (Nat.mod_add_div p 16380).symm
      simpa only [h, Nat.add_comm 1] using hm
    _ = 16380 * (k % 17 + 17*t) + 1 :=
      congrArg (fun v => 16380*v+1) (Nat.mod_add_div k 17).symm
    _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm (16380*(k%17)) _]

private theorem mod_seventeen (t v : Nat) :
    (278460*t + 16380*v + 1)%17 = (16380*v + 1)%17 := by
  calc
    _ = (278460*t + (16380*v + 1))%17 := congrArg (fun a => a%17) (Nat.add_assoc _ _ _)
    _ = ((16380*v+1) + 278460*t)%17 := congrArg (fun a => a%17) (Nat.add_comm _ _)
    _ = ((16380*v+1) + 17*(16380*t))%17 :=
      congrArg (fun a => (16380*v+1+a)%17) (Nat.mul_assoc 17 16380 t)
    _ = _ := Nat.add_mul_mod_self_left (16380*v+1) 17 (16380*t)

private theorem possibilities (a : Fin 17) : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 := by
  exact (by decide +kernel : ∀ a : Fin 17, a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16) a

theorem cover (p : Nat) (h : p % 16380 = 1) (hex : p % 17 ≠ 1) : Decomposes p := by
  let k := p/16380
  let t := k/17
  have hf : p = 278460*t + 16380*(k%17)+1 := residue_formula p h
  have hm : p % 17 = (16380*(k%17)+1)%17 :=
    (congrArg (fun v => v%17) hf).trans (mod_seventeen _ _)
  have hc := possibilities ⟨k%17, Nat.mod_lt _ (by decide)⟩
  change k%17 = 0 ∨ k%17 = 1 ∨ k%17 = 2 ∨ k%17 = 3 ∨ k%17 = 4 ∨ k%17 = 5 ∨ k%17 = 6 ∨ k%17 = 7 ∨ k%17 = 8 ∨ k%17 = 9 ∨ k%17 = 10 ∨ k%17 = 11 ∨ k%17 = 12 ∨ k%17 = 13 ∨ k%17 = 14 ∨ k%17 = 15 ∨ k%17 = 16 at hc
  rcases hc with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact (hex (by simpa only [hr] using hm)).elim
  · have hp : p = 278460*t+16381 := by simpa only [hr] using hf
    rw [hp]
    exact build 16381 t _ _ _ class1
  · have hp : p = 278460*t+32761 := by simpa only [hr] using hf
    rw [hp]
    exact build 32761 t _ _ _ class2
  · have hp : p = 278460*t+49141 := by simpa only [hr] using hf
    rw [hp]
    exact build 49141 t _ _ _ class3
  · have hp : p = 278460*t+65521 := by simpa only [hr] using hf
    rw [hp]
    exact build 65521 t _ _ _ class4
  · have hp : p = 278460*t+81901 := by simpa only [hr] using hf
    rw [hp]
    exact build 81901 t _ _ _ class5
  · have hp : p = 278460*t+98281 := by simpa only [hr] using hf
    rw [hp]
    exact build 98281 t _ _ _ class6
  · have hp : p = 278460*t+114661 := by simpa only [hr] using hf
    rw [hp]
    exact build 114661 t _ _ _ class7
  · have hp : p = 278460*t+131041 := by simpa only [hr] using hf
    rw [hp]
    exact build 131041 t _ _ _ class8
  · have hp : p = 278460*t+147421 := by simpa only [hr] using hf
    rw [hp]
    exact build 147421 t _ _ _ class9
  · have hp : p = 278460*t+163801 := by simpa only [hr] using hf
    rw [hp]
    exact build 163801 t _ _ _ class10
  · have hp : p = 278460*t+180181 := by simpa only [hr] using hf
    rw [hp]
    exact build 180181 t _ _ _ class11
  · have hp : p = 278460*t+196561 := by simpa only [hr] using hf
    rw [hp]
    exact build 196561 t _ _ _ class12
  · have hp : p = 278460*t+212941 := by simpa only [hr] using hf
    rw [hp]
    exact build 212941 t _ _ _ class13
  · have hp : p = 278460*t+229321 := by simpa only [hr] using hf
    rw [hp]
    exact build 229321 t _ _ _ class14
  · have hp : p = 278460*t+245701 := by simpa only [hr] using hf
    rw [hp]
    exact build 245701 t _ _ _ class15
  · have hp : p = 278460*t+262081 := by simpa only [hr] using hf
    rw [hp]
    exact build 262081 t _ _ _ class16

end SierpinskiResidue17


namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2_H1_R1

open SierpinskiEgyptianFractionConjecture

/-- Four explicit progressions. The assertion holds independent of primality. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 210 = 1 →
    (193 ∣ p + 4 ∨ 193 ∣ 4 * p + 1 ∨ 199 ∣ p + 9 ∨ 199 ∣ 9 * p + 1) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = p * (y * z + x * z + x * y)

/-- A bounded first denominator and complementary divisors for the remaining primes. -/
def H2 : Prop :=
  ∀ k : ℕ, let p := 278460 * k + 1
    p.Prime → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (4 * p + 1) / 5 → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 9) / 10 → q % 9 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (9 * p + 1) / 10 → q % 9 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 14) / 15 → q % 14 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (14 * p + 1) / 15 → q % 14 = 1) →
    ¬ (193 ∣ p + 4 ∨ 193 ∣ 4 * p + 1 ∨ 199 ∣ p + 9 ∨ 199 ∣ 9 * p + 1) →
    ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ u v : ℕ,
      u * v = (p * x) ^ 2 ∧ (5 * x - p) ∣ p * x + u ∧ (5 * x - p) ∣ p * x + v

/-- The three registered congruences have a single exact arithmetic parameter. -/
theorem residue_16380 {p : ℕ} (h180 : p % 180 = 1) (h7 : p % 7 = 1)
    (h13 : p % 13 = 1) : p % 16380 = 1 := by
  have h1260 : p ≡ 1 [MOD 1260] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (180 : ℕ).Coprime 7)).mp ⟨h180, h7⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (1260 : ℕ).Coprime 13)).mp
    ⟨h1260, h13⟩

private theorem split_pair {p x u v : ℕ} (hp : 0 < p) (hx : p < 5 * x)
    (huv : u * v = (p * x) ^ 2)
    (hu : (5 * x - p) ∣ p * x + u) (hv : (5 * x - p) ∣ p * x + v) :
    HasSierpinskiDecomposition p := by
  let r := 5 * x - p
  let D := p * x
  have hr : 0 < r := Nat.sub_pos_of_lt hx
  have hs : 5 * x = p + r := by dsimp [r]; omega
  have hxpos : 0 < x := by omega
  have hD : 0 < D := Nat.mul_pos hp hxpos
  obtain ⟨y, hy : D + u = r * y⟩ := hu
  obtain ⟨z, hz : D + v = r * z⟩ := hv
  have hypos : 0 < y := by
    by_contra! hh
    rw [show y = 0 by omega, Nat.mul_zero] at hy
    omega
  have hzpos : 0 < z := by
    by_contra! hh
    rw [show z = 0 by omega, Nat.mul_zero] at hz
    omega
  have hpair : r * y * z = D * (y + z) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r * (r * y * z) = (r * y) * (r * z) := by ring
      _ = (D + u) * (D + v) := by rw [← hy, ← hz]
      _ = D ^ 2 + D * u + D * v + u * v := by ring
      _ = D * ((D + u) + (D + v)) := by
        change u * v = D ^ 2 at huv
        rw [huv]
        ring
      _ = r * (D * (y + z)) := by rw [hy, hz]; ring
  apply OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity hp hxpos hypos hzpos
  calc
    5 * x * y * z = (p + r) * y * z := by rw [hs]
    _ = p * (y * z) + r * y * z := by ring
    _ = p * (y * z + x * z + x * y) := by rw [hpair]; dsimp [D]; ring

theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2.H1 := by
  intro localFour rest p hp h180 hlarge hcomp hf4 h7 h13 hd9 hshift h5 h4 h9 h9' h14 h14'
  have hbase := residue_16380 h180 h7 h13
  by_cases h17 : p % 17 = 1
  · have hclass : p % 278460 = 1 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (16380 : ℕ).Coprime 17)).mp ⟨hbase, h17⟩
    have h210 : p % 210 = 1 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 210 ∣ 16380), hbase]
    by_cases hits : (193 ∣ p + 4 ∨ 193 ∣ 4 * p + 1 ∨ 199 ∣ p + 9 ∨ 199 ∣ 9 * p + 1)
    · obtain ⟨x, y, z, hx, hy, hz, he⟩ := localFour p h210 hits
      exact OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity hp.pos hx hy hz he
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 278460 * k + 1 := ⟨p / 278460, by omega⟩
      subst p
      obtain ⟨x, hx, _, u, v, huv, hu, hv⟩ :=
        rest k hp hlarge hcomp hf4 hd9 hshift h5 h4 h9 h9' h14 h14' hits
      exact split_pair hp.pos hx huv hu hv
  · obtain ⟨x, y, z, hx, hy, hz, he⟩ := SierpinskiResidue17.cover p hbase h17
    exact OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity hp.pos hx hy hz he

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2_H1_R1
