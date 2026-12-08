import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2

/- The eleven polynomial denominator families were recorded by @MattGaiser in the
   accepted sibling proof R1.H2.R1.H2.R1.H2, Git blob
   f5c8f16842dcc4fb4ef2b8c47f960f4e64b2ff15. We verify the polynomial
   coefficients, lift their identities to every natural parameter, and use the
   new reduction's congruences directly. -/

namespace OMA.SierpinskiMod13

def add : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def mul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

def valid (r : Nat) (x y z : List Nat) : Bool :=
  decide (0 < x.headD 0 ∧ 0 < y.headD 0 ∧ 0 < z.headD 0) &&
    decide (mul [5] (mul x (mul y z)) = mul [r, 16380] (add (mul y z) (add (mul x z) (mul x y))))

theorem class2 : valid 2521 [507, 3276] [98319, 1274112, 4127760] [1278147, 16563456, 53660880] = true := by decide +kernel
theorem class3 : valid 3781 [776, 3360] [1467028, 12707520, 27518400] [30248, 131040] = true := by decide +kernel
theorem class4 : valid 5041 [45742034, 297260964, 482947920] [1014, 3276] [176943, 1146600, 1857492] = true := by decide +kernel
theorem class5 : valid 6301 [389086750, 2022926724, 2629383120] [1274, 3276] [116375, 601776, 777924] = true := by decide +kernel
theorem class6 : valid 7561 [388748815, 1684352124, 1824469920] [1547, 3276] [67235, 288036, 308448] = true := by decide +kernel
theorem class7 : valid 8821 [1385020494, 5143775364, 4775818320] [1768, 3276] [821304, 3046932, 2825928] = true := by decide +kernel
theorem class8 : valid 10081 [2024, 3276] [523204, 1696926, 1375920] [10548839048, 51353585052, 83332594800, 45075139200] = true := by decide +kernel
theorem class9 : valid 11341 [4475918447, 12929287644, 9336993120] [2275, 3276] [758975, 2189124, 1578528] = true := by decide +kernel
theorem class10 : valid 12601 [2522, 3276] [3666891, 9529758, 6191640] [95339166, 247773708, 160982640] = true := by decide +kernel
theorem class11 : valid 13861 [2651359802, 6266395044, 3702600720] [2782, 3276] [787199, 1857240, 1095444] = true := by decide +kernel
theorem class12 : valid 15121 [868852660, 1882386324, 1019556720] [3042, 3276] [517140, 1117116, 603288] = true := by decide +kernel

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
    Decomposes (16380 * t + r) := by
  have hg := Bool.and_eq_true_iff.mp h
  have hp : 0 < x.headD 0 ∧ 0 < y.headD 0 ∧ 0 < z.headD 0 := of_decide_eq_true hg.1
  have eq : mul [5] (mul x (mul y z)) = mul [r, 16380] (add (mul y z) (add (mul x z) (mul x y))) :=
    of_decide_eq_true hg.2
  refine ⟨eval x t, eval y t, eval z t, eval_pos _ _ hp.1, eval_pos _ _ hp.2.1,
    eval_pos _ _ hp.2.2, ?_⟩
  have eq' := congrArg (fun a => eval a t) eq
  have h5 : eval [5] t = 5 := by simp [eval]
  have hr : eval [r, 16380] t = 16380*t+r := by simp [eval, Nat.add_comm, Nat.mul_comm]
  simpa only [eval_mul, eval_add, h5, hr, Nat.mul_assoc, Nat.add_assoc] using eq'

private theorem residue_formula (p : Nat) (h : p % 1260 = 1) :
    p = 16380 * (p/1260/13) + 1260 * (p/1260%13) + 1 := by
  let k := p / 1260
  let t := k / 13
  calc
    p = 1260 * k + 1 := by
      have hm := (Nat.mod_add_div p 1260).symm
      simpa only [h, Nat.add_comm 1] using hm
    _ = 1260 * (k % 13 + 13*t) + 1 :=
      congrArg (fun v => 1260*v+1) (Nat.mod_add_div k 13).symm
    _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm (1260*(k%13)) _]

private theorem mod_thirteen (t v : Nat) :
    (16380*t + 1260*v + 1)%13 = (1260*v + 1)%13 := by
  calc
    _ = (16380*t + (1260*v + 1))%13 := congrArg (fun a => a%13) (Nat.add_assoc _ _ _)
    _ = ((1260*v+1) + 16380*t)%13 := congrArg (fun a => a%13) (Nat.add_comm _ _)
    _ = ((1260*v+1) + 13*(1260*t))%13 :=
      congrArg (fun a => (1260*v+1+a)%13) (Nat.mul_assoc 13 1260 t)
    _ = _ := Nat.add_mul_mod_self_left (1260*v+1) 13 (1260*t)

private theorem possibilities (a : Fin 13) : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 := by
  exact (by decide +kernel : ∀ a : Fin 13, a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12) a

theorem all_nontrivial_classes (p : Nat) (h1260 : p % 1260 = 1)
    (h0 : p % 13 ≠ 0) (h1 : p % 13 ≠ 1) : Decomposes p := by
  let k := p/1260
  let t := k/13
  have hf : p = 16380*t + 1260*(k%13)+1 := residue_formula p h1260
  have hm : p % 13 = (1260*(k%13)+1)%13 := (congrArg (fun v => v%13) hf).trans (mod_thirteen _ _)
  have hc := possibilities ⟨k%13, Nat.mod_lt _ (by decide)⟩
  change k%13 = 0 ∨ k%13 = 1 ∨ k%13 = 2 ∨ k%13 = 3 ∨ k%13 = 4 ∨ k%13 = 5 ∨ k%13 = 6 ∨ k%13 = 7 ∨ k%13 = 8 ∨ k%13 = 9 ∨ k%13 = 10 ∨ k%13 = 11 ∨ k%13 = 12 at hc
  rcases hc with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact (h1 (by simpa only [hr] using hm)).elim
  · exact (h0 (by simpa only [hr] using hm)).elim
  · have hp : p = 16380*t+2521 := by simpa only [hr] using hf
    rw [hp]
    exact build 2521 t _ _ _ class2
  · have hp : p = 16380*t+3781 := by simpa only [hr] using hf
    rw [hp]
    exact build 3781 t _ _ _ class3
  · have hp : p = 16380*t+5041 := by simpa only [hr] using hf
    rw [hp]
    exact build 5041 t _ _ _ class4
  · have hp : p = 16380*t+6301 := by simpa only [hr] using hf
    rw [hp]
    exact build 6301 t _ _ _ class5
  · have hp : p = 16380*t+7561 := by simpa only [hr] using hf
    rw [hp]
    exact build 7561 t _ _ _ class6
  · have hp : p = 16380*t+8821 := by simpa only [hr] using hf
    rw [hp]
    exact build 8821 t _ _ _ class7
  · have hp : p = 16380*t+10081 := by simpa only [hr] using hf
    rw [hp]
    exact build 10081 t _ _ _ class8
  · have hp : p = 16380*t+11341 := by simpa only [hr] using hf
    rw [hp]
    exact build 11341 t _ _ _ class9
  · have hp : p = 16380*t+12601 := by simpa only [hr] using hf
    rw [hp]
    exact build 12601 t _ _ _ class10
  · have hp : p = 16380*t+13861 := by simpa only [hr] using hf
    rw [hp]
    exact build 13861 t _ _ _ class11
  · have hp : p = 16380*t+15121 := by simpa only [hr] using hf
    rw [hp]
    exact build 15121 t _ _ _ class12

end OMA.SierpinskiMod13

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2.H2 := by
  intro p hp h180 hlarge _ _ h7 h13 _ _ _ _ _ _ _ _
  have h180eq : p ≡ 1 [MOD 180] := h180
  have h7eq : p ≡ 1 [MOD 7] := h7
  have h1260 : p % 1260 = 1 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (180 : ℕ).Coprime 7)).mp ⟨h180eq, h7eq⟩
  have hzero : p % 13 ≠ 0 := by
    intro h
    have hd : 13 ∣ p := Nat.dvd_of_mod_eq_zero h
    have he : 13 = p := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide : ¬ (13 : ℕ) = 1)
    exact (by decide : ¬ 18001 < 13) (he.symm ▸ hlarge)
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := OMA.SierpinskiMod13.all_nontrivial_classes p h1260 hzero h13
  exact OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity hp.pos hx hy hz h
