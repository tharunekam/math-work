import Init

/-! Modular witnesses for the level-18 branch at 53. The final theorem
applies to every odd multiple of each listed exponent. -/
namespace Level18SeedAudit

def seeds : List (Nat × Nat) :=
  [(9, 7464222720001),
   (19, 1708103565313),
   (73, 130248229257217),
   (107, 1149633036289),
   (109, 157129325936641),
   (113, 72984420155393),
   (127, 420841353904129),
   (137, 3304062977),
   (139, 218628097),
   (163, 1709178881),
   (173, 907018241),
   (191, 100139009),
   (193, 37641781249),
   (197, 103284737),
   (223, 108489720987649),
   (227, 66885517313),
   (229, 28694806529),
   (233, 4153409537),
   (239, 11026825217),
   (251, 11975262209)]

private def squared (a m : Nat) : Nat → Nat
  | 0 => a % m
  | k+1 => let v := squared a m k; v*v % m

private theorem squared_correct (a m k : Nat) :
    squared a m k = a^(2^k) % m := by
  induction k with
  | zero => simp [squared]
  | succ k ih =>
    simp only [squared, ih, Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two]
    exact (Nat.mul_mod _ _ _).symm

private theorem residues : seeds.all (fun (d,q) =>
    decide ((squared 53 q 18)^d % q + 1 = q)) = true := by decide +kernel

private theorem certificate_sound (a k d q : Nat)
    (top : (squared a q k)^d % q + 1 = q) : q ∣ a^(2^k*d)+1 := by
  have same : a^(2^k*d) % q + 1 = q := by
    rw [Nat.pow_mul, Nat.pow_mod (a^(2^k)) d q, ← squared_correct a q k]
    exact top
  apply Nat.dvd_iff_mod_eq_zero.mpr
  calc
    _ = (a^(2^k*d) % q + 1) % q := (Nat.mod_add_mod _ _ _).symm
    _ = 0 := by rw [same, Nat.mod_self]

/-- The displayed seed genuinely divides the indicated power plus one. -/
theorem seed_divides (d q : Nat) (h : (d,q) ∈ seeds) :
    q ∣ 53^(2^18*d) + 1 :=
  certificate_sound 53 18 d q (of_decide_eq_true (List.all_eq_true.mp residues (d,q) h))

private theorem odd_power (a k : Nat) : a+1 ∣ a^(2*k+1)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have exp : 2*(k+1)+1 = (2*k+1)+2 := by omega
    have account : (a^(2*(k+1)+1)+1) + (a+1)*a =
        (a^(2*k+1)+1)*a^2 + (a+1) := by
      rw [exp, Nat.pow_add]
      simp only [Nat.add_mul, Nat.one_mul, Nat.pow_two]
      omega
    have whole := Nat.dvd_add (Nat.dvd_trans ih (Nat.dvd_mul_right _ (a^2)))
      (Nat.dvd_refl (a+1))
    rw [← account] at whole
    have left := Nat.dvd_sub whole (Nat.dvd_mul_right (a+1) a)
    simpa using left

/-- Every odd multiple keeps the same forced divisor. -/
theorem odd_multiple (d q k : Nat) (h : (d,q) ∈ seeds) :
    q ∣ 53^((2^18*d)*(2*k+1))+1 := by
  rw [Nat.pow_mul]
  exact Nat.dvd_trans (seed_divides d q h) (odd_power _ _)

end Level18SeedAudit
