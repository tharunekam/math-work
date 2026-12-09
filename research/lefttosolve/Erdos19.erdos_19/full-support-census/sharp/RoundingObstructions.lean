import SharpExtremizers

/-! Integral point weights and a divisor give a lower bound for every
proper coloring. The checks at the end use either an eleven-point set with
divisor two or point weights 2 and 1 with divisor three. -/
namespace E19Sharp

theorem mass_mul_right {α : Type} (xs : List α) (f : α → Nat) (n : Nat) :
    mass xs (fun a => f a*n) = mass xs f*n := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih => simp only [mass,ih,Nat.add_mul]

theorem select_weight {α : Type} (xs : List α) (active : α → Bool) (n : Nat) :
    mass xs (fun a => if active a then n else 0) =
      mass xs (fun a => if active a then 1 else 0)*n := by
  rw [←mass_mul_right]
  apply mass_congr
  intro a _
  cases active a <;> simp

def indicator10 (bs : List Nat) (c : Nat → Fin 10) (p : Nat) (col : Fin 10) :=
  mass bs (fun b => if c b=col then bit b p else 0)

def load (pts : List Nat) (w : Nat → Nat) (b : Nat) :=
  mass pts (fun p => bit b p * w p)

theorem ten_group (bs : List Nat) (c : Nat → Fin 10) (u : Nat → Nat) :
    mass (List.finRange 10) (fun col => mass bs (fun b => if c b=col then u b else 0))
      = mass bs u := by
  rw [swap]
  apply mass_congr
  intro b _
  have one : ∀ j : Fin 10, mass (List.finRange 10) (fun col => if j=col then 1 else 0)=1 :=
    by decide +kernel
  have h := select_weight (List.finRange 10) (fun col => decide (c b=col)) (u b)
  simpa [one] using h

theorem mass_const {α : Type} (xs : List α) (v : Nat) :
    mass xs (fun _ => v)=xs.length*v := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih => simp only [mass,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem one_load_bound (pts bs : List Nat) (w : Nat → Nat) (c : Nat → Fin 10)
    (col : Fin 10) (proper : ∀ p∈pts,indicator10 bs c p col≤1) :
    mass bs (fun b => if c b=col then load pts w b else 0)≤mass pts w := by
  have eq : mass bs (fun b => if c b=col then load pts w b else 0) =
      mass bs (fun b => mass pts (fun p => (if c b=col then bit b p else 0) * w p)) := by
    apply mass_congr
    intro b _
    by_cases h : c b=col
    · simp [h,load]
    · simp [h,mass_zero]
  rw [eq,swap]
  apply mass_mono
  intro p hp
  rw [mass_mul_right]
  simpa [indicator10] using (Nat.mul_le_mul_right (w p) (proper p hp))

theorem rounding_obstruction (pts bs : List Nat) (w : Nat → Nat) (d : Nat) (positive : 0<d)
    (gap : 10*(mass pts w/d) < mass bs (fun b => load pts w b/d)) :
    ¬∃ c : Nat → Fin 10, ∀ p∈pts,∀ col,indicator10 bs c p col≤1 := by
  rintro ⟨c,proper⟩
  have per (col : Fin 10) :
      mass bs (fun b => if c b=col then load pts w b / d else 0)≤mass pts w / d := by
    apply (Nat.le_div_iff_mul_le positive).2
    rw [←mass_mul_right]
    apply Nat.le_trans _ (one_load_bound pts bs w c col (fun p hp => proper p hp col))
    apply mass_mono
    intro b _
    by_cases h : c b=col
    · simpa [h] using Nat.div_mul_le_self (load pts w b) d
    · simp [h]
  have bound := mass_mono (List.finRange 10)
    (fun col => mass bs (fun b => if c b=col then load pts w b/d else 0))
    (fun _ => mass pts w/d) (fun col _ => per col)
  rw [ten_group,mass_const] at bound
  have len : (List.finRange 10).length=10 := by decide
  rw [len] at bound
  omega

end E19Sharp
#print axioms E19Sharp.rounding_obstruction
