import IndexCorrespondence

namespace W24.FirstOrder

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | i + 1, f => total i f + f i

def triangular (k : Nat) (f : Nat → Nat → Nat) : Nat :=
  total k (fun t => total (t+1) (fun a => f a (t-a)))

theorem total_mono (k : Nat) (f g : Nat → Nat) (h : ∀ i, i < k → f i ≤ g i) :
    total k f ≤ total k g := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self _))

theorem triangular_mono (k : Nat) (f g : Nat → Nat → Nat)
    (h : ∀ a b, a+b < k → f a b ≤ g a b) : triangular k f ≤ triangular k g := by
  apply total_mono
  intro t ht
  apply total_mono
  intro a ha
  apply h
  rw [Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt_succ ha)]
  exact ht

theorem total_add (k : Nat) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total, ih]; ac_rfl

theorem total_mul (k c : Nat) (f : Nat → Nat) :
    total k (fun i => c * f i) = c * total k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total, ih, Nat.mul_add]

theorem total_const (k c : Nat) : total k (fun _ => c) = k*c := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih => simp only [total, ih, Nat.succ_mul]

theorem triangular_add (k : Nat) (f g : Nat → Nat → Nat) :
    triangular k (fun a b => f a b + g a b) = triangular k f + triangular k g := by
  simp only [triangular, total_add]

theorem triangular_mul (k c : Nat) (f : Nat → Nat → Nat) :
    triangular k (fun a b => c*f a b) = c * triangular k f := by
  simp only [triangular, total_mul]

theorem total_shift (t : Nat) (f : Nat → Nat) :
    total (t+1) f = f 0 + total t (fun a => f (a+1)) := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    change total (t+1) f + f (t+1) = f 0 + (total t (fun a => f (a+1)) + f (t+1))
    rw [ih, Nat.add_assoc]

theorem total_reverse (t : Nat) (f : Nat → Nat) :
    total (t+1) (fun a => f (t-a)) = total (t+1) f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [total_shift (t+1) (fun a => f ((t+1)-a))]
    simp only [Nat.sub_zero, Nat.succ_sub_succ, ih]
    exact Nat.add_comm _ _

theorem cell_identity (A B a b : Nat) :
    let m := A+a
    let n := B+b
    (m*n+a*n+b*m)*(A*B) + (a*a*n*B + b*b*m*A + a*b*m*n) = (m*n)*(m*n) := by
  dsimp
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

theorem cell_bound (m n a b : Nat) (ha : a ≤ m) (hb : b ≤ n) :
    (m*n+a*n+b*m)*((m-a)*(n-b)) ≤ (m*n)*(m*n) := by
  have e := cell_identity (m-a) (n-b) a b
  simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at e
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)


abbrev rows := W24.Recovery.partialRowCount

def offsetMass (k : Nat) := triangular k (fun a _ => a)

theorem sum_successors (k : Nat) : total k (fun a => a+1) = rows k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change total k (fun a => a+1) + (k+1) = rows k + (k+1)
    rw [ih]

theorem triangular_const (k c : Nat) :
    triangular k (fun _ _ => c) = c * rows k := by
  have h := triangular_mul k c (fun _ _ => 1)
  have h1 : triangular k (fun _ _ => 1) = rows k := by
    simpa only [triangular, total_const, Nat.mul_one] using sum_successors k
  simpa only [Nat.mul_one, h1] using h

theorem offset_second (k : Nat) : triangular k (fun _ b => b) = offsetMass k := by
  apply congrArg (total k)
  funext t
  exact total_reverse t (fun a => a)

theorem offset_step (k : Nat) : offsetMass (k+1) = offsetMass k + rows k := by
  change offsetMass k + total (k+1) (fun a => a) = _
  rw [total_shift k, Nat.zero_add, sum_successors]

theorem six_offset_mass (s : Nat) :
    6 * offsetMass (s+1) = s*(s+1)*(s+2) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [offset_step (s+1), Nat.mul_add, ih]
    have h : 6*rows (s+1) = 3*((s+1)*(s+2)) := by
      calc
        _ = 3*(2*rows (s+1)) := Nat.mul_assoc 3 2 _
        _ = _ := by rw [W24.Recovery.partial_row_count]
    rw [h]
    calc
      _ = (s+3) * ((s+1)*(s+2)) := by rw [Nat.add_mul]; ac_rfl
      _ = _ := by ac_rfl

theorem triangular_linear (k c u v : Nat) :
    triangular k (fun a b => c+u*a+v*b) =
      c*rows k + (u+v)*offsetMass k := by
  rw [triangular_add, triangular_add, triangular_const, triangular_mul, triangular_mul,
    offset_second, Nat.add_mul]
  change c*rows k + u*offsetMass k + v*offsetMass k = _
  ac_rfl

theorem six_linear (s c u v : Nat) :
    6*(c*rows (s+1) + (u+v)*offsetMass (s+1)) =
      3*c*((s+1)*(s+2)) + (u+v)*(s*(s+1)*(s+2)) := by
  rw [Nat.mul_add]
  apply congrArg₂ Nat.add
  · calc
      _ = (3*c)*(2*rows (s+1)) := by
        change (3*2)*(c*rows (s+1)) = _
        ac_rfl
      _ = _ := by rw [W24.Recovery.partial_row_count]
  · rw [← six_offset_mass]
    ac_rfl

/-- For rank `s+1`, let `D` clear the denominators of the classical
rectangular expectation. This is its first-order lower bound, multiplied
by the positive common denominator `6*m*n*(s+1)*D`. -/
theorem rectangular_mean_lower (s m n D : Nat) (w : Nat → Nat → Nat)
    (hm : s+1 ≤ m) (hn : s+1 ≤ n)
    (hw : ∀ a b, a+b < s+1 → ((m-a)*(n-b))*w a b = D) :
    D*(3*(m*n)*((s+1)*(s+2)) + (n+m)*(s*(s+1)*(s+2))) ≤
      6*((m*n)*(m*n)*triangular (s+1) w) := by
  have h : triangular (s+1) (fun a b => D*(m*n+n*a+m*b)) ≤
      triangular (s+1) (fun a b => ((m*n)*(m*n))*w a b) := by
    apply triangular_mono
    intro a b hp
    have h1 := Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_of_lt hp) hm)
    have h2 := Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_of_lt hp) hn)
    have he := Nat.mul_le_mul_right (w a b) (cell_bound m n a b h1 h2)
    rw [Nat.mul_assoc (m*n+a*n+b*m), hw a b hp] at he
    rw [Nat.mul_comm D, Nat.mul_comm n a, Nat.mul_comm m b]
    exact he
  rw [triangular_mul, triangular_linear, triangular_mul] at h
  calc
    _ = 6*(D*(m*n*rows (s+1) + (n+m)*offsetMass (s+1))) := by
      rw [← six_linear]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 6 h

#print axioms cell_identity
#print axioms six_offset_mass
#print axioms rectangular_mean_lower
end W24.FirstOrder
