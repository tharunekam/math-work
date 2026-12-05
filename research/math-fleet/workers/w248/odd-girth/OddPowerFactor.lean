import ModularPower

namespace CayleyGrowth.OddPowerFactor

open MO515077.ModularPower

def add (x y : Matrix) : Matrix := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sub (x y : Matrix) : Matrix := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def scale (r : Int) (x : Matrix) : Matrix := ⟨r*x.a,r*x.b,r*x.c,r*x.d⟩

def powers (x : Matrix) : Nat → Matrix
  | 0 => identity
  | i+1 => mul (powers x i) x

def level (x : Matrix) : Nat → Int
  | 0 => 1
  | i+1 => level x i + tr (powers x (i+1))

theorem one_mul (x : Matrix) : mul identity x = x := by
  cases x
  simp [mul, identity]

theorem powers_add (x : Matrix) (j k : Nat) :
    powers x (j+k) = mul (powers x j) (powers x k) := by
  induction k with
  | zero => simp [powers, mul_one]
  | succ k ih =>
    change mul (powers x (j+k)) x = mul (powers x j) (mul (powers x k) x)
    rw [ih, mul_assoc]

theorem powers_det {x : Matrix} (hx : det x = 1) (i : Nat) : det (powers x i) = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [powers, det_mul, ih, hx, Int.one_mul]

private theorem cayley_hamilton {x : Matrix} (hx : det x = 1) :
    add (mul x x) identity = scale (tr x) x := by
  cases x
  simp only [add, mul, identity, scale, tr, det, Matrix.mk.injEq] at *
  grind

private theorem sub_mul (x y z : Matrix) :
    mul (sub x y) z = sub (mul x z) (mul y z) := by
  cases x; cases y; cases z
  simp only [sub,mul,Matrix.mk.injEq]
  grind

private theorem scale_mul (r : Int) (x y : Matrix) :
    mul (scale r x) y = scale r (mul x y) := by
  cases x; cases y
  simp only [scale,mul,Matrix.mk.injEq]
  grind

private theorem factor_step (a p r : Matrix) (n : Int)
    (hc : add r identity = scale (tr p) p)
    (hi : sub r a = scale n (sub (mul p a) p)) :
    sub (mul r a) identity = scale (n + tr p) (sub (mul p a) p) := by
  have rearrange : sub (mul r a) identity =
      add (sub r a) (sub (mul (add r identity) a) (add r identity)) := by
    clear hc hi
    cases r; cases a
    simp only [add,sub,mul,identity,Matrix.mk.injEq]
    grind
  rw [rearrange,hi,hc,scale_mul]
  generalize mul p a = x
  generalize tr p = t
  clear hi hc rearrange
  cases x; cases p
  simp only [sub,scale,add,Matrix.mk.injEq]
  grind

/-- The odd power minus the identity factors by one plus the sum of the
traces of its first half-powers. -/
theorem odd_power_factor {a : Matrix} (ha : det a = 1) (j : Nat) :
    sub (powers a (j+j+1)) identity =
      scale (level a j) (sub (powers a (j+1)) (powers a j)) := by
  induction j with
  | zero =>
    simp [powers,level,sub,scale,identity]
  | succ j ih =>
    let p := powers a (j+1)
    let r := powers a ((j+j+1)+1)
    have hsq : r = mul p p := by
      change powers a ((j+j+1)+1) = _
      rw [show (j+j+1)+1=(j+1)+(j+1) by omega, powers_add]
    have hc : add r identity = scale (tr p) p := by
      rw [hsq]
      exact cayley_hamilton (powers_det ha (j+1))
    have hi := congrArg (fun y => mul y a) ih
    change mul (sub _ _) _ = mul (scale _ _) _ at hi
    rw [sub_mul, one_mul, scale_mul, sub_mul] at hi
    rw [show (j+1)+(j+1)+1 = ((j+j+1)+1)+1 by omega]
    exact factor_step a p r (level a j) hc hi

private theorem trace_step (b a : Matrix) (ha : det a = 1) :
    tr (mul (mul b a) a) = tr a * tr (mul b a) - tr b := by
  cases a; cases b
  simp only [mul,tr,det] at *
  grind

theorem even_traces {a : Matrix} (ha : det a = 1) (ht : (2:Int) ∣ tr a) (i : Nat) :
    (2:Int) ∣ tr (powers a i) := by
  have both : ∀ j, (2:Int) ∣ tr (powers a j) ∧ (2:Int) ∣ tr (powers a (j+1)) := by
    intro j
    induction j with
    | zero =>
      constructor
      · exact ⟨1,rfl⟩
      · change (2:Int) ∣ tr (mul identity a)
        rw [one_mul]
        exact ht
    | succ j ih =>
      obtain ⟨k,hk⟩ := ih.1
      obtain ⟨u,hu⟩ := ht
      refine ⟨ih.2, ⟨u * tr (powers a (j+1)) - k, ?_⟩⟩
      change tr (mul (mul (powers a j) a) a) = _
      rw [trace_step _ _ ha,hk,hu]
      change _ = 2 * (u * tr (mul (powers a j) a) - k)
      grind
  exact (both i).1

theorem level_odd {a : Matrix} (ha : det a = 1) (ht : (2:Int) ∣ tr a) (j : Nat) :
    ∃ v, level a j = 2*v+1 := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨u,hu⟩ := even_traces ha ht (j+1)
    exact ⟨v+u, by rw [level,hv,hu]; omega⟩

def translation : Matrix := ⟨1,1,0,1⟩
def seed (m : Nat) : Matrix := mul (power m) translation

theorem seed_det (m : Nat) : det (seed m) = 1 := by
  rw [seed,det_mul,det_power]
  decide

theorem seed_trace_even (m : Nat) : (2:Int) ∣ tr (seed m) := by
  cases m with
  | zero => exact ⟨1,rfl⟩
  | succ m =>
    refine ⟨7*U (m+1) - U m, ?_⟩
    rw [seed, power_entries]
    simp only [mul,tr,translation]
    omega

theorem odd_level_closed_word (m : Nat) :
    (∃ v, level (seed m) m = 2*v+1) ∧
    sub (powers (seed m) (m+m+1)) identity =
      scale (level (seed m) m) (sub (powers (seed m) (m+1)) (powers (seed m) m)) :=
  ⟨level_odd (seed_det m) (seed_trace_even m) m, odd_power_factor (seed_det m) m⟩

end CayleyGrowth.OddPowerFactor

#print axioms CayleyGrowth.OddPowerFactor.odd_power_factor
#print axioms CayleyGrowth.OddPowerFactor.even_traces
#print axioms CayleyGrowth.OddPowerFactor.odd_level_closed_word
