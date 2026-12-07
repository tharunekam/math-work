import Init.Omega

namespace MO460505.ExactSignedRows

def eval : List Int → List Int → Int
  | a::r, b::s => a*b + eval r s
  | _, _ => 0

def add : List Int → List Int → List Int
  | [], s => s
  | r, [] => r
  | a::r, b::s => (a+b)::add r s

def scale (k : Int) (r : List Int) : List Int := r.map (k * ·)

private theorem eval_add (r s x : List Int) : eval (add r s) x = eval r x + eval s x := by
  induction r generalizing s x with
  | nil => cases x <;> simp [add,eval]
  | cons a r ih =>
    cases s with
    | nil => cases x <;> simp [add,eval]
    | cons b s =>
      cases x with
      | nil => rfl
      | cons v x => simp only [add,eval,Int.add_mul,ih]; omega

private theorem eval_scale (k : Int) (r x : List Int) : eval (scale k r) x = k * eval r x := by
  induction r generalizing x with
  | nil => cases x <;> simp [scale,eval]
  | cons a r ih =>
    cases x with
    | nil => simp [scale,eval]
    | cons b s =>
      change (k*a)*b + eval (scale k r) s = k*(a*b+eval r s)
      rw [ih, Int.mul_add, Int.mul_assoc]

private theorem row_certificate (r s t u v x : List Int) (a b c d k : Int)
    (nz : k ≠ 0) (id : add (scale a r) (add (scale b s) (add (scale c t) (scale d u))) = scale k v)
    (hr : eval r x=0) (hs : eval s x=0) (ht : eval t x=0) (hu : eval u x=0) : eval v x=0 := by
  have h := congrArg (fun row => eval row x) id
  change eval (add (scale a r) (add (scale b s) (add (scale c t) (scale d u)))) x = eval (scale k v) x at h
  simp only [eval_add,eval_scale,hr,hs,ht,hu,Int.mul_zero,Int.add_zero] at h
  exact (Int.mul_eq_zero.mp h.symm).resolve_left nz
def twelveR0 : List Int := [1, -1, 1, 1, 1]
def twelveR1 : List Int := [0, -8, 6, 9, 12]
def twelveR2 : List Int := [0, -88, 45, 108, 198]
def twelveR3 : List Int := [0, -1760, 540, 2268, 5940]

theorem twelve_moments (x : List Int)
    (h0 : eval twelveR0 x = 0)
    (h1 : eval twelveR1 x = 0)
    (h2 : eval twelveR2 x = 0)
    (h3 : eval twelveR3 x = 0)
    : eval [-729, 1, 0, 0, 0] x = 0 ∧ eval [-264, 0, 1, 0, 0] x = 0 ∧ eval [-440, 0, 0, 1, 0] x = 0 ∧ eval [-24, 0, 0, 0, 1] x = 0 := by
  constructor
  · exact row_certificate twelveR0 twelveR1 twelveR2 twelveR3 _ x (-2916) (936) (-72) (1) (4) (by decide) (by decide) h0 h1 h2 h3
  · constructor
    · exact row_certificate twelveR0 twelveR1 twelveR2 twelveR3 _ x (-14256) (4620) (-358) (5) (54) (by decide) (by decide) h0 h1 h2 h3
    · constructor
      · exact row_certificate twelveR0 twelveR1 twelveR2 twelveR3 _ x (-11880) (3795) (-290) (4) (27) (by decide) (by decide) h0 h1 h2 h3
      · exact row_certificate twelveR0 twelveR1 twelveR2 twelveR3 _ x (-2592) (852) (-68) (1) (108) (by decide) (by decide) h0 h1 h2 h3
def fifteenR0 : List Int := [1, -1, 1, 1, 1, 1]
def fifteenR1 : List Int := [0, -10, 6, 9, 12, 15]
def fifteenR2 : List Int := [0, -140, 45, 108, 198, 315]
def fifteenR3 : List Int := [0, -3640, 540, 2268, 5940, 12285]

theorem fifteen_moments (x : List Int)
    (h0 : eval fifteenR0 x = 0)
    (h1 : eval fifteenR1 x = 0)
    (h2 : eval fifteenR2 x = 0)
    (h3 : eval fifteenR3 x = 0)
    : eval [7290, -50, 729, 0, 0, 0] x = 0 ∧ eval [-4860, -130, 0, 243, 0, 0] x = 0 ∧ eval [3645, -95, 0, 0, 243, 0] x = 0 ∧ eval [-2916, -4, 0, 0, 0, 729] x = 0 := by
  constructor
  · exact row_certificate fifteenR0 fifteenR1 fifteenR2 fifteenR3 _ x (7290) (-1746) (99) (-1) (1) (by decide) (by decide) h0 h1 h2 h3
  · constructor
    · exact row_certificate fifteenR0 fifteenR1 fifteenR2 fifteenR3 _ x (-4860) (1395) (-90) (1) (1) (by decide) (by decide) h0 h1 h2 h3
    · constructor
      · exact row_certificate fifteenR0 fifteenR1 fifteenR2 fifteenR3 _ x (3645) (-1125) (81) (-1) (1) (by decide) (by decide) h0 h1 h2 h3
      · exact row_certificate fifteenR0 fifteenR1 fifteenR2 fifteenR3 _ x (-2916) (936) (-72) (1) (1) (by decide) (by decide) h0 h1 h2 h3

def dualFour : List Int := [-21840,0,201,-78,129,-1365,1]

/-- The fourth Krawtchouk coefficient satisfies M times B4 = 32805 - 15M.
    Coordinates are [1,M,A6,A9,A12,A15,M*B4]. -/
theorem fifteen_dual_four (x : List Int)
    (h0 : eval fifteenR0 x=0) (h1 : eval fifteenR1 x=0)
    (h2 : eval fifteenR2 x=0) (h3 : eval fifteenR3 x=0)
    (h4 : eval dualFour x=0) : eval [-32805,15,0,0,0,0,1] x=0 := by
  have extra : eval [-10965,15,-201,78,-129,1365] x=0 :=
    row_certificate fifteenR0 fifteenR1 fifteenR2 fifteenR3 _ x
      (-10965) 3279 (-234) 3 1 (by decide) (by decide) h0 h1 h2 h3
  have eq : add [-10965,15,-201,78,-129,1365] dualFour = [-32805,15,0,0,0,0,1] := by decide
  rw [← eq, eval_add,extra,h4]
  decide

end MO460505.ExactSignedRows
