import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

namespace W115Phantom

def z : Nat := 65537
structure Window where
  loN : Nat
  loD : Nat
  hiN : Nat
  hiD : Nat
  capTwo : Nat := 0

def badPrefix (w : Window) (n d : Nat) : Bool :=
  decide (2*d ≤ n ∨ w.hiN*d < w.hiD*n ∨ (0 < w.capTwo ∧ 2^(w.capTwo+1) ∣ n))

def rowCount (h : Nat) : Nat := if h ≤ z^2 then 2 else if h ≤ z^3 then 3 else 8

inductive Cert where
  | abundantPrefix
  | tail
  | advance (next : Nat) (ws : List Nat) (rest : Cert)
  | choose (yes no : Cert)

def subproducts : List Nat → List Nat
  | [] => [1]
  | r :: rs => let ds := subproducts rs; ds ++ ds.map (r * ·)

def candTest (y l h : Nat) (ws : List Nat) : Bool :=
  decide (y < l ∨ h ≤ y ∨ y = z) ||
    ws.any fun f => decide (1 < f ∧ f < y ∧ y % f = 0)

def candLoop (D l h : Nat) (ws : List Nat) : Nat → Bool
  | 0 => true
  | b + 1 => decide (2 ^ (b+1) * D ≤ l) ||
     (candTest (2 ^ (b+1) * D - 1) l h ws && candLoop D l h ws b)

/-- A prime of the form 2^b*d−1 below h has 2*d≤h.
Discard larger subset products before doing any interval arithmetic. -/
def boundedProducts (h : Nat) : List Nat → List Nat
  | [] => [1]
  | r :: rs =>
    let ds := boundedProducts h rs
    ds ++ (ds.filter (fun d => decide (2*r*d ≤ h))).map (r * ·)

def valueGap (v l h : Nat) (ws : List Nat) : Bool :=
  decide (h < 2*v) || candLoop v l h ws (Nat.log2 (h/v)+1)

def gap (roots : List Nat) (l h : Nat) (ws : List Nat) : Bool :=
  decide (l ≤ h ∧ h ≤ z ^ (rowCount h)) &&
    (boundedProducts h roots).all fun d =>
      (List.range (rowCount h)).all fun j =>
        valueGap (z^j*d) l h ws

def tailOK (w : Window) (roots : List Nat) (num den l : Nat) : Bool :=
  let M := l-1
  (List.range 7).any fun t =>
    let k := 2 * roots.length + (4*t+12)
    decide (k < M ∧ 2*M ≤ z^(t+2) ∧ num*M*w.loD < den*(M-k)*w.loN)

def takeRoots (roots : List Nat) (x : Nat) : List Nat :=
  roots.filter (fun r => decide ((x+1) % r ≠ 0)) ++ [x]

end W115Phantom

namespace W115Phantom

/-- If all candidate slots below a bound were eliminated, any slot hit by a
represented number has passed the local compositeness test. -/
theorem candLoop_sound {D l h : Nat} {ws : List Nat} (hd : 0 < D) :
    ∀ B, candLoop D l h ws B = true → ∀ b, 0 < b → b ≤ B →
      l ≤ 2 ^ b * D - 1 → candTest (2 ^ b * D - 1) l h ws = true := by
  intro B
  induction B with
  | zero => intro _ b hb hb'; omega
  | succ B ih =>
    intro hl b hb hb' hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (Nat.two_pow_pos _) hd
    have hmono : 2 ^ b * D ≤ 2 ^ (B+1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) hb')
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht,hl⟩
    · omega
    · by_cases heq : b=B+1
      · simpa [heq] using ht
      · exact ih hl b hb (by omega) hLb

theorem candTest_no_prime {y l h : Nat} {ws : List Nat} (hp : y.Prime)
    (hl : l ≤ y) (hh : y < h) (hn : y ≠ z) : candTest y l h ws = false := by
  simp only [candTest, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or,
    not_lt.mpr hl, not_le.mpr hh, hn, not_false_eq_true, and_self, true_and]
  apply List.any_eq_false.mpr
  intro f hf
  have hnot : ¬(1 < f ∧ f < y ∧ y % f = 0) := by
    rintro ⟨h1,h2,hmod⟩
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  simp [hnot]

theorem boundedProducts_complete {h d : Nat} (rs : List Nat)
    (hd : d ∈ subproducts rs) (bound : 2*d ≤ h) (dp : 0 < d) : d ∈ boundedProducts h rs := by
  induction rs generalizing d with
  | nil => simpa only [subproducts, boundedProducts] using hd
  | cons r rs ih =>
    simp only [subproducts, List.mem_append, List.mem_map] at hd
    simp only [boundedProducts, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rcases hd with a | ⟨s,hs,rfl⟩
    · exact Or.inl (ih a bound dp)
    · have rp : 0 < r := Nat.pos_of_mul_pos_right dp
      have sp : 0 < s := Nat.pos_of_mul_pos_left dp
      have sb : 2*s ≤ h := le_trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left s rp)) bound
      exact Or.inr ⟨s,⟨ih hs sb sp, by simpa only [Nat.mul_assoc] using bound⟩,rfl⟩

/-- A prime in the sorted-prefix gap cannot have the canonical next-prime
shape 2^b z^j d - 1. Here d is a subset product of prefix roots. -/
theorem gap_sound {roots ws : List Nat} {l h y d b j : Nat}
    (ok : gap roots l h ws = true) (hp : y.Prime) (hy : y ≠ z)
    (hl : l ≤ y) (hh : y < h) (hd : d ∈ subproducts roots) (hdpos : 0 < d)
    (hb : 0 < b) (eqn : y+1 = 2^b * z^j * d) : False := by
  simp only [gap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have hb2 : 2 ≤ 2^b := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ b by omega)
    simpa using this
  have hj : j < rowCount h := by
    by_contra! tooLarge
    have hz2 : z^(rowCount h) ≤ z^j := Nat.pow_le_pow_right (by decide : 0 < z) tooLarge
    have hright : 2^b*z^j ≤ 2^b*z^j*d := Nat.le_mul_of_pos_right _ hdpos
    have htwo : 2*z^j ≤ 2^b*z^j := Nat.mul_le_mul_right _ hb2
    have hzpos : 0 < z^j := Nat.pow_pos (by decide : 0 < z)
    omega
  have hvpos : 0 < z^j*d := Nat.mul_pos (Nat.pow_pos (by decide : 0 < z)) hdpos
  have hyEq : 2^b * (z^j*d) = y+1 := by simpa [Nat.mul_assoc] using eqn.symm
  have hbd : 2^b ≤ h / (z^j*d) := (Nat.le_div_iff_mul_le hvpos).mpr (by omega)
  have hlog : b ≤ (h / (z^j*d)).log2 := by
    have hpos : 0 < h / (z^j*d) := lt_of_lt_of_le (Nat.two_pow_pos _) hbd
    exact (Nat.le_log2 hpos.ne').mpr hbd
  have limv : 2*(z^j*d) ≤ h := by
    calc
      _ ≤ 2^b*(z^j*d) := Nat.mul_le_mul_right _ hb2
      _ ≤ h := by omega
  have limd : 2*d ≤ h := le_trans
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide : 0 < z)))) limv
  have vok := ok.2 d (boundedProducts_complete roots hd limd hdpos) j (List.mem_range.mpr hj)
  have hloop : candLoop (z^j*d) l h ws (Nat.log2 (h/(z^j*d))+1) = true := by
    simpa [valueGap, Nat.not_lt.mpr limv] using vok
  have htest := candLoop_sound hvpos _ hloop b hb
    (Nat.le_succ_of_le hlog) (show l ≤ 2^b*(z^j*d)-1 by omega)
  rw [hyEq, Nat.add_sub_cancel] at htest
  rw [candTest_no_prime hp hl hh hy] at htest
  contradiction

/-- The four interfaces link the verified decision tree to a mathematical
model of one possible solution. The gap branch only requires the usual
next-prime factorization, without any primality oracle. -/
structure Model (w : Window) (Inv : List Nat → Nat → Nat → Nat → Prop) : Prop where
  abundantPrefix : ∀ {rs n d l}, Inv rs n d l → badPrefix w n d = true → False
  tail : ∀ {rs n d l}, Inv rs n d l → tailOK w rs n d l = true → False
  step : ∀ {rs n d l}, Inv rs n d l →
    Inv (takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ Inv rs n d (l+1)
  next : ∀ {rs n d l h}, Inv rs n d l → l ≤ h →
    Inv rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*z^j*d0 ∧
        Inv (takeRoots rs y) (n*(y+1)) (d*y) (y+1)
  advance : ∀ {rs n d l h}, Inv rs n d l → l ≤ h →
    Inv rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*z^j*d0

end W115Phantom
