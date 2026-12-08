import Init

namespace IntegerCancellation

def known : List Nat := [3,5,7,19,31,223,607]
def labels : List Nat := [31,223,607]
def spent : Nat := 3*5*7*19

theorem known_products : (known.map (·+1)).prod = 2^23*spent ∧ known.prod = spent*labels.prod := by decide

theorem initial {A kernel Qplus Qprod : Nat} (f : Nat → Nat)
    (mul : ∀ a b, f (a*b) = f a * f b) (two : f (2^23) = 1)
    (spent_fixed : f spent = spent) (labels_fixed : f labels.prod = labels.prod)
    (removed : f kernel = 1) (ordinary : f Qprod = Qprod)
    (balance : A * ((known.map (·+1)).prod * Qplus) = kernel * (known.prod * Qprod)) :
    f Qplus ∣ labels.prod * Qprod := by
  have mapped := congrArg f balance
  rw [known_products.1, known_products.2] at mapped
  simp only [mul, two, spent_fixed, labels_fixed, removed, ordinary, Nat.one_mul] at mapped
  refine ⟨f A, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < spent by decide)
  calc
    spent * (labels.prod * Qprod) = (spent * labels.prod) * Qprod := by ac_rfl
    _ = f A * (spent * f Qplus) := mapped.symm
    _ = spent * (f Qplus * f A) := by ac_rfl

private theorem map_prod (f : Nat → Nat) (one : f 1 = 1) (mul : ∀ a b, f (a*b) = f a * f b)
    (values : List Nat) : f values.prod = (values.map f).prod := by
  induction values with
  | nil => exact one
  | cons a rest ih => simp only [List.prod_cons, List.map_cons, mul, ih]

private theorem map_pow (f : Nat → Nat) (one : f 1 = 1) (mul : ∀ a b, f (a*b) = f a * f b)
    (v k : Nat) : f (v^k) = (f v)^k := by
  induction k with
  | zero => simpa using one
  | succ k ih => simp only [Nat.pow_succ, mul, ih]

private theorem fixed_product (f : Nat → Nat) (one : f 1 = 1) (mul : ∀ a b, f (a*b) = f a * f b)
    (values : List Nat) (fixed : ∀ x ∈ values, f x = x) : f values.prod = values.prod := by
  induction values with
  | nil => exact one
  | cons a rest ih =>
    rw [List.prod_cons, mul, fixed a (by simp), ih (fun x hx => fixed x (by simp [hx]))]

private theorem cleared_product (f : Nat → Nat) (one : f 1 = 1) (mul : ∀ a b, f (a*b) = f a * f b)
    (e : Nat → Nat) (repeated : List Nat) (killed : ∀ x ∈ repeated, f x = 1) :
    f (repeated.map (fun q => q^(e q))).prod = 1 := by
  induction repeated with
  | nil => exact one
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, mul, map_pow f one mul, killed a (by simp),
      Nat.one_pow, Nat.one_mul, ih (fun x hx => killed x (by simp [hx]))]

/-- Initial ordinary-prime tags from the full product balance after the three special primes are erased. -/
theorem initial_on_lists {A a : Nat} (f e : Nat → Nat) (Q repeated : List Nat)
    (one : f 1 = 1) (mul : ∀ a b, f (a*b) = f a * f b) (two : f 2 = 1)
    (core : ∀ x ∈ known, f x = x) (fresh : ∀ x ∈ Q, f x = x)
    (killed : ∀ x ∈ repeated, f x = 1)
    (balance : A * ((known.map (·+1)).prod * (Q.map (·+1)).prod) =
      (2^a * (repeated.map (fun q => q^(e q))).prod) * (known.prod * Q.prod)) :
    (Q.map (fun p => f (p+1))).prod ∣ labels.prod * Q.prod := by
  have s3 := core 3 (by decide); have s5 := core 5 (by decide)
  have s7 := core 7 (by decide); have s19 := core 19 (by decide)
  have sf : f spent = spent := by simp only [spent, mul, s3, s5, s7, s19]
  have lf := fixed_product f one mul labels (fun x hx => core x (by
    have sub : ∀ y ∈ labels, y ∈ known := by decide
    exact sub x hx))
  have power (k : Nat) : f (2^k) = 1 := by rw [map_pow f one mul, two, Nat.one_pow]
  have rm : f (2^a * (repeated.map (fun q => q^e q)).prod) = 1 := by
    rw [mul, power, cleared_product f one mul e repeated killed, Nat.one_mul]
  have result := initial f mul (power 23) sf lf rm (fixed_product f one mul Q fresh) balance
  simpa [map_prod f one mul, List.map_map, Function.comp_def] using result

#print axioms initial_on_lists
#print axioms initial
end IntegerCancellation
