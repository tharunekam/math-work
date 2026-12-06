import Init

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace A154258.ModularGap

structure Band where
  lo : Int
  hi : Int
  deriving DecidableEq

def ordinary : Nat → Band
  | 1 => ⟨6179, 6182⟩
  | 2 => ⟨3818, 3821⟩
  | 3 => ⟨2358, 2364⟩
  | 4 => ⟨1454, 1463⟩
  | _ => ⟨0, 910⟩

def squared : Nat → Band
  | 0 => ⟨2760, 2768⟩
  | 1 => ⟨1052, 1060⟩
  | 2 => ⟨400, 408⟩
  | _ => ⟨0, 157⟩

def withSign (positive : Bool) (a : Band) : Band :=
  if positive then a else ⟨-a.hi, -a.lo⟩

def target (wrap : Bool) : Band :=
  if wrap then ⟨-5800, -5100⟩ else ⟨4200, 4900⟩

def meets (a b targetBand : Band) : Bool :=
  decide (a.lo + b.lo ≤ targetBand.hi ∧ targetBand.lo ≤ a.hi + b.hi)

abbrev Pattern := Nat × Nat × Bool × Bool × Bool

def survivors : List Pattern :=
  [1,2,3,4,5].flatMap fun i =>
  [0,1,2,3].flatMap fun j =>
  [false,true].flatMap fun posA =>
  [false,true].flatMap fun posB =>
  [false,true].filterMap fun wrap =>
    if meets (withSign posA (ordinary i)) (withSign posB (squared j)) (target wrap) then
      some (i,j,posA,posB,wrap)
    else none

theorem exactly_six_patterns : survivors =
    [(1, 1, false, true, true), (1, 2, false, true, true),
     (2, 1, true, true, false), (2, 2, true, true, false),
     (3, 0, false, false, true), (4, 0, true, true, false)] := by decide

theorem meets_of_sum {a b t : Band} {x y : Int}
    (xa : a.lo ≤ x) (xb : x ≤ a.hi) (ya : b.lo ≤ y) (yb : y ≤ b.hi)
    (hlo : t.lo ≤ x + y) (hhi : x + y ≤ t.hi) : meets a b t = true := by
  simp only [meets, decide_eq_true_eq]
  omega

/-- A positive residual cannot move backwards into a shift-free open interval. -/
theorem residual_lower_of_gap {M lo hi r p s n : Nat}
    (hM : 0 < M) (hrM : r < M) (hr : r ≤ hi) (hp : 0 < p)
    (hn : n = p + s) (hmod : n % M = r)
    (hgap : ¬(lo < s % M ∧ s % M < hi)) : r - lo ≤ p := by
  by_cases hsmall : p < r - lo
  · have hpl : p < M := by omega
    have hs : s % M < M := Nat.mod_lt _ hM
    have hsum : (p + s % M) % M = r := by
      calc
        (p + s % M) % M = (p % M + s % M) % M := by rw [Nat.mod_eq_of_lt hpl]
        _ = (p + s) % M := (Nat.add_mod _ _ _).symm
        _ = r := by simpa [hn] using hmod
    by_cases hcarry : p + s % M < M
    · rw [Nat.mod_eq_of_lt hcarry] at hsum
      exact False.elim (hgap ⟨by omega, by omega⟩)
    · have hle : M ≤ p + s % M := by omega
      have hrem : p + s % M - M < M := by omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hrem] at hsum
      omega
  · omega

#print axioms exactly_six_patterns
#print axioms meets_of_sum
#print axioms residual_lower_of_gap

end A154258.ModularGap
