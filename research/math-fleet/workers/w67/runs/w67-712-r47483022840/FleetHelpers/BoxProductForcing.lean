import FleetHelpers.BoxProductMean

namespace FleetHelpers.BoxProductForcing
open FleetHelpers.BoxProductMean
noncomputable section
variable {V : Type*}

def Tuple (V : Type*) : ℕ → Type _
  | 0 => PUnit
  | n+1 => V × Tuple V n

def point (v : V) : Mean V where
  avg f := f v
  add _ _ := rfl
  scale _ _ := rfl
  one := rfl
  mono _ _ h := h v

def law (M : Mean V) : (n : ℕ) → Mean (Tuple V n)
  | 0 => point PUnit.unit
  | n+1 => prod M (law M n)

def product (f : V → ℝ) : (n : ℕ) → Tuple V n → ℝ
  | 0, _ => 1
  | n+1, p => f p.1*product f n p.2

theorem product_pos {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    ∀ v : Tuple V n, 0 ≤ product f n v := by
  induction n with
  | zero => intro v; exact zero_le_one
  | succ n ih => intro v; exact mul_nonneg (hf v.1) (ih v.2)

theorem expand (M : Mean V) (f : V → ℝ) (n : ℕ) :
    (law M n).avg (product f n) = (M.avg f)^n := by
  induction n with
  | zero => simp [law,point,product]
  | succ n ih =>
    change M.avg (fun x => (law M n).avg fun v => f x*product f n v) = _
    simp only [(law M n).scale,scale_right,ih,pow_succ]
    all_goals ring

theorem law_comm (M : Mean V) (h : Comm M M) (n : ℕ) : Comm M (law M n) := by
  induction n with
  | zero => intro f; rfl
  | succ n ih => exact prod_comm M M (law M n) h ih

def edge (M : Mean V) (k : V → V → V → ℝ) : ℝ :=
  M.avg fun x => M.avg fun y => M.avg fun z => k x y z

def line (k : V → V → V → ℝ) (c : ℕ) (z : Tuple V c) (x y : V) : ℝ := product (k x y) c z

def sheet (k : V → V → V → ℝ) (b c : ℕ) (z : Tuple V c) (y : Tuple V b) (x : V) : ℝ :=
  product (line k c z x) b y

def box (M : Mean V) (k : V → V → V → ℝ) (a b c : ℕ) : ℝ :=
  (law M c).avg fun z => (law M b).avg fun y => (law M a).avg (product (sheet k b c z y) a)

theorem line_mean (M : Mean V) (comm : Comm M M) (k : V → V → V → ℝ) (c : ℕ) :
    M.avg (fun x => M.avg fun y => (M.avg (k x y))^c) =
    (law M c).avg (fun z => M.avg fun x => M.avg (line k c z x)) := by
  calc
    _ = M.avg (fun x => M.avg fun y => (law M c).avg (fun z => line k c z x y)) :=
      congrArg M.avg (funext fun x => congrArg M.avg (funext fun y => (expand M (k x y) c).symm))
    _ = M.avg (fun x => (law M c).avg fun z => M.avg (line k c z x)) :=
      congrArg M.avg (funext fun x => law_comm M comm c (fun y z => line k c z x y))
    _ = _ := law_comm M comm c (fun x z => M.avg (line k c z x))

theorem sheet_mean (M : Mean V) (comm : Comm M M) (k : V → V → V → ℝ) (b c : ℕ) :
    (law M c).avg (fun z => M.avg fun x => (M.avg (line k c z x))^b) =
    (law M c).avg (fun z => (law M b).avg fun y => M.avg (sheet k b c z y)) := by
  apply congrArg (law M c).avg
  funext z
  calc
    _ = M.avg (fun x => (law M b).avg fun y => sheet k b c z y x) :=
      congrArg M.avg (funext fun x => (expand M (line k c z x) b).symm)
    _ = _ := law_comm M comm b (fun x y => sheet k b c z y x)

theorem forced (M : Mean V) (comm : Comm M M) (k : V → V → V → ℝ)
    (hk : ∀ x y z, 0 ≤ k x y z) (a b c : ℕ) : (edge M k)^(c*b*a) ≤ box M k a b c := by
  have ek : 0 ≤ edge M k := nonneg M fun x => nonneg M fun y => nonneg M (hk x y)
  have hl : ∀ z x y, 0 ≤ line k c z x y := fun z x y => product_pos (hk x y) c z
  have hs : ∀ z y x, 0 ≤ sheet k b c z y x := fun z y x => product_pos (hl z x) b y
  have A := jensen (prod M M) (fun p => M.avg (k p.1 p.2)) (fun p => nonneg M (hk _ _)) c
  change (edge M k)^c ≤ M.avg (fun x => M.avg fun y => (M.avg (k x y))^c) at A
  rw [line_mean M comm] at A
  have B := jensen (prod (law M c) M) (fun p => M.avg (line k c p.1 p.2))
    (fun p => nonneg M (hl _ _)) b
  change ((law M c).avg (fun z => M.avg fun x => M.avg (line k c z x)))^b ≤
    (law M c).avg (fun z => M.avg fun x => (M.avg (line k c z x))^b) at B
  rw [sheet_mean M comm] at B
  have AB := (pow_le_pow_left₀ (pow_nonneg ek c) A b).trans B
  have C := jensen (prod (law M c) (law M b)) (fun p => M.avg (sheet k b c p.1 p.2))
    (fun p => nonneg M (hs _ _)) a
  change ((law M c).avg (fun z => (law M b).avg fun y => M.avg (sheet k b c z y)))^a ≤
    (law M c).avg (fun z => (law M b).avg fun y => (M.avg (sheet k b c z y))^a) at C
  have ABC := (pow_le_pow_left₀ (pow_nonneg (pow_nonneg ek c) b) AB a).trans C
  unfold box
  simp_rw [expand]
  simpa only [pow_mul] using ABC

theorem finite_forced (I : Finset V) (w : V → ℝ) (hw : ∀ x∈I, 0 ≤ w x)
    (mass : ∑ x∈I,w x = 1) (k : V → V → V → ℝ) (hk : ∀ x y z, 0 ≤ k x y z)
    (a b c : ℕ) : (edge (finite I w hw mass) k)^(c*b*a) ≤ box (finite I w hw mass) k a b c :=
  forced _ (finite_comm I w hw mass) k hk a b c
end
end FleetHelpers.BoxProductForcing
