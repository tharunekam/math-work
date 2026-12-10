import lemmas.SunRepeatedPeriodsA62e

/-!
# Wide columns for the fixed-input restricted square sieve

A translated row list can lose at most one entry for each prohibited early
exponent. Apply this once to the entire list of rows for a column. This
permits up to 144 floor(E / 211) column exponents at the same size bound.
Here E = (M+1)t. RowSupply is the precise remaining input to this theorem.

The order sieve belongs to sess-20261208-1450-91c7b2, scaled injection to
sess-20261208-0538-137e, and the prime-three columns to sess-20261210-0037-a639.
Quantitative extension by sess-20261210-0100-a62e.
-/

namespace SunWideColumnsA62e
open SunRepeatedPeriodsA62e SunThreeColumnsA639

/-- Put one independent selection of R rows from each of t windows into
one indexed family. Quotient and remainder recover the two indices. -/
theorem rows {M R n α β t : Nat} {P : Nat → Prop}
    (supply : RowSupply M R n α β P) (d : Nat) :
    ∃ f : Fin (t * R) → Nat, (∀ i j, f i = f j → i = j) ∧
      ∀ i, t + 1 ≤ f i ∧ f i ≤ (M + 1) * t ∧
        (α * 9 ^ (f i) + β * 25 ^ d ≤ n → P (n - α * 9 ^ (f i) - β * 25 ^ d)) := by
  let start (q : Nat) := t + 1 + M * q
  let localRow (q : Nat) := Classical.choose (pick (supply (start q) d))
  have facts (q : Nat) := Classical.choose_spec (pick (supply (start q) d))
  have pos (i : Fin (t * R)) : 0 < R := by
    have h := Nat.zero_lt_of_lt i.isLt
    by_cases hz : R = 0
    · rw [hz, Nat.mul_zero] at h
      omega
    · omega
  let block (i : Fin (t * R)) := i.val / R
  let slot (i : Fin (t * R)) : Fin R := ⟨i.val % R, Nat.mod_lt _ (pos i)⟩
  let offset (i : Fin (t * R)) := localRow (block i) (slot i)
  let f (i : Fin (t * R)) := offset i + start (block i)
  have small (i : Fin (t * R)) : offset i < M :=
    ((facts (block i)).2 (slot i)).1
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have hsplit : offset i + M * block i = offset j + M * block j := by
      change offset i + (t + 1 + M * block i) = offset j + (t + 1 + M * block j) at h
      omega
    obtain ⟨hq, ho⟩ := split_block (small i) (small j) hsplit
    change localRow (block i) (slot i) = localRow (block j) (slot j) at ho
    rw [hq] at ho
    have hs : slot i = slot j := (facts (block j)).1 (slot i) (slot j) ho
    have hr := congrArg (fun z : Fin R => z.val) hs
    change i.val % R = j.val % R at hr
    change i.val / R = j.val / R at hq
    apply Fin.ext
    calc
      i.val = i.val % R + R * (i.val / R) := (Nat.mod_add_div _ _).symm
      _ = j.val % R + R * (j.val / R) := by rw [hr, hq]
      _ = j.val := Nat.mod_add_div _ _
  · intro i
    have qb : block i < t := (Nat.div_lt_iff_lt_mul (pos i)).mpr i.isLt
    have limit := Nat.mul_le_mul_left M qb
    rw [Nat.mul_succ] at limit
    have sm := small i
    refine ⟨?_, ?_, ((facts (block i)).2 (slot i)).2⟩
    · change t + 1 ≤ offset i + (t + 1 + M * block i)
      omega
    · change offset i + (t + 1 + M * block i) ≤ (M + 1) * t
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Raising the cutoff by one excludes at most one value of an injection.
Iteration keeps the full predicate even when loss is larger than N. -/
theorem trim {N start loss : Nat} {Q : Nat → Prop}
    (input : ∃ f : Fin N → Nat, (∀ i j, f i = f j → i = j) ∧
      ∀ i, start ≤ f i ∧ Q (f i)) :
    ∃ f : Fin (N - loss) → Nat, (∀ i j, f i = f j → i = j) ∧
      ∀ i, start + loss ≤ f i ∧ Q (f i) := by
  induction loss with
  | zero => exact input
  | succ loss ih =>
    obtain ⟨f, inj, good⟩ := ih
    have one : ∃ cut : Nat, ∀ i : Fin (N - loss), f i = start + loss → i.val = cut := by
      by_cases bad : ∃ j : Fin (N - loss), f j = start + loss
      · obtain ⟨j, hj⟩ := bad
        refine ⟨j.val, ?_⟩
        intro i hi
        exact congrArg (fun z : Fin (N - loss) => z.val) (inj i j (hi.trans hj.symm))
      · exact ⟨N - loss, fun i hi => False.elim (bad ⟨i, hi⟩)⟩
    obtain ⟨cut, avoids⟩ := one
    let bump (x : Nat) := if x < cut then x else x + 1
    have bound (x : Nat) : bump x ≤ x + 1 ∧ bump x ≠ cut := by
      unfold bump
      split <;> omega
    have unique (x y : Nat) (h : bump x = bump y) : x = y := by
      unfold bump at h
      split at h <;> split at h <;> omega
    let embedIndex (i : Fin (N - loss.succ)) : Fin (N - loss) :=
      ⟨bump i.val, by
        have hi := i.isLt
        have hb := (bound i.val).1
        omega⟩
    refine ⟨fun i => f (embedIndex i), ?_, ?_⟩
    · intro i j h
      have hs := inj (embedIndex i) (embedIndex j) h
      apply Fin.ext
      exact unique i.val j.val (congrArg (fun z : Fin (N - loss) => z.val) hs)
    · intro i
      have ne : f (embedIndex i) ≠ start + loss :=
        fun he => (bound i.val).2 (avoids (embedIndex i) he)
      have lo := (good (embedIndex i)).1
      have lower : start + loss.succ ≤ f (embedIndex i) := by omega
      exact ⟨lower, (good (embedIndex i)).2⟩

/-- The original period from SunPeelingCertificateA639, given literally so
this geometric estimate does not require the numerical certificate as an import. -/
def cap : Nat := 1043568702275174901969771680700965075118593392386724675135658122645202900710876363726638983895329859457157915927497709124328625618788627568252066339219127125075959239966376656961707566756175581896139115193542235941446243191569566519355879910190513772908941055342017807117975221538745492484674239383378578765495066401181535968832018668314869305616648484781271411363571435617608379505681180220046117606895395045634482457040287873456263440409646260323276523214952101551486651191458617519476600623693871708285681198635496517159217380602226689110198099772868221456121617276476554259102245799713745912483313332215225795811430958904624093861373757375

/-- Each group of 144 consecutive second exponents fits into 211 units
of the first-exponent budget. -/
theorem height (E : Nat) : 25 ^ (9 * (16 * (E / 211))) ≤ 9 ^ E := by
  have base : 25 ^ 144 ≤ 9 ^ 211 := by decide +kernel
  have powered := Nat.pow_le_pow_left base (E / 211)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at powered
  rw [← Nat.mul_assoc]
  exact Nat.le_trans powered
    (Nat.pow_le_pow_right (by decide : 0 < 9) (by omega : 211 * (E / 211) ≤ E))

/-- After discarding the early rows the separation modulus covers all
selected columns. The exponent stays at 1353 until t reaches 676, then
each extra row block multiplies the modulus by nine. -/
theorem width {M t : Nat} (hM : M ≤ cap) :
    9 * (16 * (((M + 1) * t) / 211)) ≤ 3 ^ (2 * (t + 1 + (676 - t)) - 1) := by
  have budget (x : Nat) : 9 * (16 * (x / 211)) ≤ x := by omega
  have bound (j : Nat) : (cap + 1) * (676 + j) ≤ 3 ^ (1353 + 2 * j) := by
    induction j with
    | zero => decide +kernel
    | succ j ih =>
      have grow := Nat.mul_le_mul_left (cap + 1)
        (by omega : 676 + (j + 1) ≤ (676 + j) * 9)
      rw [← Nat.mul_assoc] at grow
      rw [show 1353 + 2 * (j + 1) = 1353 + 2 * j + 2 by omega, Nat.pow_add]
      exact Nat.le_trans grow (Nat.mul_le_mul_right 9 ih)
  have h₁ : (M + 1) * t ≤ (cap + 1) * t :=
    Nat.mul_le_mul_right t (Nat.succ_le_succ hM)
  have h₂ := Nat.mul_le_mul_left (cap + 1) (by omega : t ≤ 676 + (t - 676))
  rw [show 2 * (t + 1 + (676 - t)) - 1 = 1353 + 2 * (t - 676) by omega]
  exact Nat.le_trans (budget _) (Nat.le_trans h₁ (Nat.le_trans h₂ (bound (t - 676))))

/-- One residual for each selected column and each retained row index. -/
def WideFamily (n M t J K α β : Nat) (P : Nat → Prop) : Prop :=
  ∃ F : (Fin J × Fin (if n % 3 = 1 then 2 else 9) × Fin K) → Nat,
    (∀ x y, F x = F y → x = y) ∧ ∀ x,
      0 < F x ∧ F x % 4 = 1 ∧ (¬ 3 ∣ F x ∨ (9 ∣ F x ∧ ¬ 27 ∣ F x)) ∧ P (F x) ∧
      ∃ b d : Nat, t + 1 ≤ b ∧ b ≤ (M + 1) * t ∧ d < 9 * J ∧
        n = F x + α * 9 ^ b + β * 25 ^ d

/-- Discard up to loss early first exponents once in each column. -/
theorem wide_rectangle {n M t J R α β k loss : Nat} {P : Nat → Prop}
    (ht : 1 ≤ t) (shape : (α = 4 ∧ β = 4) ∨ (α = 4 ∧ β = 1) ∨ (α = 1 ∧ β = 1))
    (hc : (1 + α + β) % 4 = n % 4)
    (size : 8 * 9 ^ ((M + 1) * t) < n)
    (hheight : 25 ^ (9 * J) ≤ 9 ^ ((M + 1) * t))
    (sep : k + 1 ≤ 2 * (t + 1 + loss)) (hwidth : 9 * J ≤ 3 ^ k)
    (supply : RowSupply M R n α β P) :
    WideFamily n M t J (t * R - loss) α β P := by
  have hb : β = 1 ∨ β = 4 := by rcases shape with h | h | h <;> omega
  have coef : α + β ≤ 8 := by rcases shape with h | h | h <;> omega
  let C := if n % 3 = 1 then 2 else 9
  have col : ∃ xs : List Nat, xs.Nodup ∧ C ≤ xs.length ∧ ∀ d ∈ xs, d ∈ columns n β :=
    ⟨columns n β, columns_nodup _ _, by rw [columns_length n β hb]; exact Nat.le_refl C, fun _ h => h⟩
  obtain ⟨u, uinj, ugood⟩ := pick col
  have ub (z : Fin C) : u z < 9 := column_lt (ugood z)
  let K := t * R - loss
  have chooseRows (d : Nat) : ∃ f : Fin K → Nat, (∀ i j, f i = f j → i = j) ∧
      ∀ i, t + 1 + loss ≤ f i ∧ f i ≤ (M + 1) * t ∧
        (α * 9 ^ (f i) + β * 25 ^ d ≤ n → P (n - α * 9 ^ (f i) - β * 25 ^ d)) :=
    trim (N := t * R) (start := t + 1) (loss := loss)
      (Q := fun b => b ≤ (M + 1) * t ∧
        (α * 9 ^ b + β * 25 ^ d ≤ n → P (n - α * 9 ^ b - β * 25 ^ d)))
      (rows (t := t) supply d)
  let f (d : Nat) := Classical.choose (chooseRows d)
  have facts (d : Nat) := Classical.choose_spec (chooseRows d)
  let X := Fin J × Fin C × Fin K
  let d (x : X) := 9 * x.1.val + u x.2.1
  let b (x : X) := f (d x) x.2.2
  let F (x : X) := n - (α * 9 ^ b x + β * 25 ^ d x)
  have bd (x : X) : t + 1 + loss ≤ b x ∧ b x ≤ (M + 1) * t :=
    ⟨((facts (d x)).2 x.2.2).1, ((facts (d x)).2 x.2.2).2.1⟩
  have dd (x : X) : d x < 9 * J := by
    have := ub x.2.1
    have := x.1.isLt
    dsimp only [d]
    omega
  have fit (x : X) : α * 9 ^ b x + β * 25 ^ d x < n := by
    have h9 := Nat.pow_le_pow_right (by decide : 0 < 9) (bd x).2
    have h25 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 25) (Nat.le_of_lt (dd x))) hheight
    have hsum := Nat.add_le_add (Nat.mul_le_mul_left α h9) (Nat.mul_le_mul_left β h25)
    rw [← Nat.add_mul] at hsum
    exact Nat.lt_of_le_of_lt (Nat.le_trans hsum (Nat.mul_le_mul_right _ coef)) size
  have eqn (x : X) : n = F x + α * 9 ^ b x + β * 25 ^ d x := by
    have := fit x
    dsimp only [F]
    omega
  refine ⟨F, ?_, ?_⟩
  · rintro ⟨j,z,w⟩ ⟨j',z',w'⟩ he
    let x : X := (j,z,w)
    let y : X := (j',z',w')
    have off : α * 9 ^ b x + β * 25 ^ d x = α * 9 ^ b y + β * 25 ^ d y := by
      have hx := eqn x
      have hy := eqn y
      change F x = F y at he
      omega
    obtain ⟨be,de⟩ := SunParitySieve.scaled_injective (k := k) shape
      (by have := (bd x).1; omega) (by have := (bd y).1; omega)
      (Nat.lt_of_lt_of_le (dd x) hwidth) (Nat.lt_of_lt_of_le (dd y) hwidth) off
    have de' : u z + 9 * j.val = u z' + 9 * j'.val := by
      change 9 * j.val + u z = 9 * j'.val + u z' at de
      omega
    obtain ⟨hj,hz⟩ := split_block (ub z) (ub z') de'
    have ej : j = j' := Fin.ext hj
    have ez : z = z' := uinj z z' hz
    change f (9 * j.val + u z) w = f (9 * j'.val + u z') w' at be
    subst j'
    subst z'
    have ew : w = w' := (facts (9 * j.val + u z)).1 w w' be
    subst w'
    rfl
  · intro x
    have fits := fit x
    have pos : 0 < F x := by dsimp only [F]; omega
    have mod4 : F x % 4 = 1 := by
      have p9 : 9 ^ b x % 4 = 1 := by
        rw [Nat.pow_mod, show 9 % 4 = 1 by decide, Nat.one_pow]
      have p25 : 25 ^ d x % 4 = 1 := by
        rw [Nat.pow_mod, show 25 % 4 = 1 by decide, Nat.one_pow]
      have r9 : (α * 9 ^ b x) % 4 = α % 4 := by
        rw [Nat.mul_mod, p9, Nat.mul_one, Nat.mod_mod]
      have r25 : (β * 25 ^ d x) % 4 = β % 4 := by
        rw [Nat.mul_mod, p25, Nat.mul_one, Nat.mod_mod]
      have := eqn x
      omega
    have hp : P (F x) := by
      dsimp only [F]
      rw [← Nat.sub_sub]
      exact ((facts (d x)).2 x.2.2).2.2 (Nat.le_of_lt fits)
    exact ⟨pos, mod4, translated_column (ugood x.2.1) x.1.val α (b x)
      (by have := (bd x).1; omega) (Nat.le_of_lt fits), hp, b x, d x,
      by have := (bd x).1; omega, (bd x).2, dd x, eqn x⟩

/-- The same input threshold now supports 16 floor((M+1)t/211) blocks
of nine columns. Each such block contributes two or nine usable columns,
and at least tR − (676 − t) rows survive in each usable column.
Both subtractions are natural subtractions. -/
theorem wide {n M t R : Nat} {P : Nat → Prop}
    (ht : 1 ≤ t) (hM : M ≤ cap)
    (hc : n % 4 ≠ 0) (size : 8 * 9 ^ ((M + 1) * t) < n)
    (supply : ∀ α β : Nat, (α = 1 ∨ α = 4) → (β = 1 ∨ β = 4) → RowSupply M R n α β P) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧
      WideFamily n M t (16 * (((M + 1) * t) / 211)) (t * R - (676 - t)) (4 ^ a) (4 ^ c) P := by
  have build {α β : Nat}
      (shape : (α = 4 ∧ β = 4) ∨ (α = 4 ∧ β = 1) ∨ (α = 1 ∧ β = 1))
      (h : (1 + α + β) % 4 = n % 4) : WideFamily n M t (16 * (((M + 1) * t) / 211)) (t * R - (676 - t)) α β P :=
    wide_rectangle (k := 2 * (t + 1 + (676 - t)) - 1) (loss := 676 - t)
      ht shape h size (height ((M + 1) * t)) (by omega) (width hM)
      (supply α β (by rcases shape with h | h | h <;> omega)
        (by rcases shape with h | h | h <;> omega))
  have cases4 : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases cases4 with h | h | h
  · exact ⟨1, 1, by decide, by decide, build (α := 4) (β := 4)
      (Or.inl ⟨rfl, rfl⟩) (by omega)⟩
  · exact ⟨1, 0, by decide, by decide, build (α := 4) (β := 1)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by omega)⟩
  · exact ⟨0, 0, by decide, by decide, build (α := 1) (β := 1)
      (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega)⟩

end SunWideColumnsA62e
