import Rule30WesternSeparation

/-!
# Exact western first-arrival thresholds through odd multiples of eight

The western diagonals at depths 3, 8, 29 and 400 are the familiar
period-doubling diagonals from the sponsor's left oscillator work. For
spacing four, distance three is the first western observer whose records
agree through age 28. For spacing eight, distance 105 is the first whose
records agree through age 399. The same thresholds hold for odd multiples
of those spacings. The certificates use ordinary kernel reduction.
-/

namespace W51.WesternCutoffs

open W51.FrozenCorrection W51.WesternSeparation

private def advance (x : ℕ) := (x <<< 2) ^^^ ((x <<< 1) ||| x)

private def row : ℕ → ℕ
  | 0 => 1
  | t+1 => advance (row t)

private theorem advance_bit (x j : ℕ) :
    (advance x).testBit j =
      xor (decide (2≤j) && x.testBit (j-2)) ((decide (1≤j) && x.testBit (j-1)) || x.testBit j) := by
  simp only [advance,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]

private theorem physical (t j : ℕ) : (row t).testBit j = west j t := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have outside : west (j+1) 0=false :=
        W51.TwoFronts.right_exterior 0 (((j+1 : ℕ) : ℤ)-(0:ℤ)) (by omega)
      rw [outside]
      change (1:ℕ).testBit j.succ=false
      rw [Nat.testBit_succ]
      exact Nat.zero_testBit j
  | succ t ih =>
    have edge : (row t).testBit 0=true := (ih 0).trans (west_zero t)
    change (advance (row t)).testBit j = west j (t+1)
    rw [advance_bit]
    rcases j with _ | _ | j
    · change (false ^^ (false || (row t).testBit 0)) = west 0 (t+1)
      rw [edge,west_zero] <;> decide
    · change (false ^^ ((row t).testBit 0 || (row t).testBit 1)) = west 1 (t+1)
      rw [edge,west_one] <;> cases (row t).testBit 1 <;> decide
    · rw [show decide (2≤j+2)=true from decide_eq_true (by omega),
        show decide (1≤j+2)=true from decide_eq_true (by omega)]
      change ((row t).testBit j ^^ ((row t).testBit (j+1) || (row t).testBit (j+2))) =
        west (j+2) (t+1)
      rw [west_step,ih j,ih (j+1),ih (j+2)]

private theorem from_mask {t u R : ℕ} (equal : row t % 2^(R+1) = row u % 2^(R+1)) :
    Agree t u R := by
  intro j hj
  have eq := congrArg (fun x : ℕ => x.testBit j) equal
  simpa only [Nat.testBit_mod_two_pow,show decide (j<R+1)=true from decide_eq_true (by omega),
    Bool.true_and,physical] using eq

private theorem many {t q R : ℕ} (h : Agree t (t+q) R) (k : ℕ) :
    Agree t (t+k*q) R := by
  induction k with
  | zero => intro j _; simp
  | succ k ih =>
    intro j hj
    have endstep := steps h (k*q) j hj
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (ih j hj).trans (by simpa only [show t+q+k*q=t+k*q+q by omega] using endstep)

private def Certificate (p R U : ℕ) : Prop :=
  row U % 2^(R-1+1) = row (U+p) % 2^(R-1+1) ∧
  row U % 2^(R+1) = row (U+2*p) % 2^(R+1) ∧
  (row U).testBit R ≠ (row (U+p)).testBit R

private theorem certified (p R U : ℕ) (positive : 0<p)
    (c : Certificate p R U) : cutoff p positive = R := by
  obtain ⟨low,cycle,disagrees⟩ := c
  have prior := (cutoff_gt_iff p (R-1) positive).mpr ⟨U,from_mask low⟩
  rcases lt_trichotomy (cutoff p positive) R with small | equal | large
  · omega
  · exact equal
  · obtain ⟨S,h⟩ := (cutoff_gt_iff p R positive).mp large
    let V := U+S*(2*p)
    have positive2 : 0<2*p := by omega
    have sv : S≤V := (Nat.le_mul_of_pos_right S positive2).trans (Nat.le_add_left _ _)
    have rep : Agree U V R := many (from_mask cycle) S
    have middle := steps h (V-S) R (Nat.le_refl _)
    rw [show S+(V-S)=V by omega,show S+p+(V-S)=V+p by omega] at middle
    have equalAt := (rep R (Nat.le_refl _)).trans
      (middle.trans (steps rep p R (Nat.le_refl _)).symm)
    exact False.elim (disagrees ((physical U R).trans (equalAt.trans (physical (U+p) R).symm)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
/-- Exact eventual least ages for unit, doubled, quadrupled and eightfold gaps. -/
theorem first_four :
    cutoff 1 (by decide)=3 ∧ cutoff 2 (by decide)=8 ∧
    cutoff 4 (by decide)=29 ∧ cutoff 8 (by decide)=400 := by
  exact ⟨certified 1 3 2 (by decide) (by unfold Certificate; decide +kernel),
    certified 2 8 2 (by decide) (by unfold Certificate; decide +kernel),
    certified 4 29 31 (by decide) (by unfold Certificate; decide +kernel),
    certified 8 400 501 (by decide) (by unfold Certificate; decide +kernel)⟩

private def check : ℕ → ℕ → ℕ → ℕ → Bool
  | _,_,_,0 => true
  | x,y,a,n+1 =>
    decide (x.testBit a = y.testBit a) && check (advance x) (advance y) (a+1) n

private theorem reading (d r : ℕ) : (row (d+r)).testBit r = trace d r :=
  (physical (d+r) r).trans (chart d r).symm

private theorem sound (d e a n : ℕ) (ok : check (row (d+a)) (row (e+a)) a n = true) :
    ∀ r < n, trace d (a+r)=trace e (a+r) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp ok
    intro r hr
    cases r with
    | zero =>
      have value : (row (d+a)).testBit a = (row (e+a)).testBit a := of_decide_eq_true both.1
      simpa only [Nat.add_zero,reading] using value
    | succ r =>
      have start : check (row (d+(a+1))) (row (e+(a+1))) (a+1) n=true := both.2
      have later := ih (a+1) start r (by omega)
      simpa only [show (a+1)+r=a+(r+1) by omega] using later

private theorem starts (d p R witness : ℕ) (bound : witness≤R)
    (after : check (row (d+1)) (row (d+1+p)) 0 (R+1)=true)
    (before : (row (d+witness)).testBit witness ≠ (row (d+p+witness)).testBit witness) :
    ∀ e, Prefix e (e+p) R ↔ d+1≤e := by
  have base : Prefix (d+1) (d+1+p) R := by
    intro r hr
    simpa only [Nat.zero_add] using sound (d+1) (d+1+p) 0 (R+1) after r (by omega)
  intro e
  constructor
  · intro h
    by_contra! early
    have shifted := farther h (d-e) witness bound
    rw [show e+(d-e)=d by omega,show e+p+(d-e)=d+p by omega] at shifted
    exact before ((reading d witness).trans (shifted.trans (reading (d+p) witness).symm))
  · intro late
    have shifted := farther base (e-(d+1))
    rwa [show d+1+(e-(d+1))=e by omega,show d+1+p+(e-(d+1))=e+p by omega] at shifted

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
/-- Spacings four and eight first attain their longest matching prefixes
at starting distances three and 105. -/
theorem first_plateau (d : ℕ) :
    (Prefix d (d+4) 28 ↔ 3≤d) ∧ (Prefix d (d+8) 399 ↔ 105≤d) := by
  exact ⟨starts 2 4 28 20 (by decide) (by decide +kernel) (by decide +kernel) d,
    starts 104 8 399 367 (by decide) (by decide +kernel) (by decide +kernel) d⟩


private theorem flip {a b R : ℕ} (h : Prefix a b R) : Prefix b a R :=
  fun r hr => (h r hr).symm

private theorem join {a b c R : ℕ} (ab : Prefix a b R) (bc : Prefix b c R) : Prefix a c R :=
  fun r hr => (ab r hr).trans (bc r hr)

private theorem orbit {d p R : ℕ} (h : Prefix d (d+p) R) (s k : ℕ) :
    Prefix (d+s) (d+s+k*p) R := by
  induction k with
  | zero => intro r _; simp
  | succ k ih =>
    have next := farther h (s+k*p)
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply join ih
    rwa [show d+(s+k*p)=d+s+k*p by omega,
      show d+p+(s+k*p)=d+s+k*p+p by omega] at next

-- Once a record repeats at any positive spacing, every eventual period
-- of this record process already applies at this starting distance.
private theorem pullback {d p D P R : ℕ} (positive : 0<p)
    (h : Prefix d (d+p) R) (eventual : Prefix D (D+P) R) : Prefix d (d+P) R := by
  let k := D*p
  have big : D≤k := Nat.le_mul_of_pos_right D positive
  have left : Prefix d (d+k) R := by simpa [k] using orbit h 0 D
  have right : Prefix (d+P) (d+k+P) R := by
    simpa only [show d+P+D*p=d+k+P by dsimp [k]; omega] using orbit h P D
  have middle := farther eventual (d+k-D)
  rw [show D+(d+k-D)=d+k by omega,show D+P+(d+k-D)=d+k+P by omega] at middle
  exact join (join left middle) (flip right)

private theorem structure_of_onset (D P R : ℕ) (positive : 0<P)
    (onset : ∀ d, Prefix d (d+P) R ↔ D≤d)
    (apart : ∀ i j : Fin P, Prefix (D+i.val) (D+j.val) R → i=j) (d e : ℕ) :
    Prefix d e R ↔ d=e ∨ D≤d ∧ D≤e ∧ (d-D)%P=(e-D)%P := by
  have cycle := (onset D).mpr (Nat.le_refl _)
  have lower {a b : ℕ} (lt : a<b) (h : Prefix a b R) : D≤a := by
    have original : Prefix a (a+(b-a)) R := by rwa [show a+(b-a)=b by omega]
    exact (onset a).mp (pullback (by omega : 0<b-a) original cycle)
  have canonical (n : ℕ) (hn : D≤n) : Prefix (D+(n-D)%P) n R := by
    have sum := Nat.mod_add_div (n-D) P
    rw [Nat.mul_comm P ((n-D)/P)] at sum
    have o := orbit cycle ((n-D)%P) ((n-D)/P)
    rwa [show D+(n-D)%P+((n-D)/P)*P=n by omega] at o
  constructor
  · intro same
    by_cases equal : d=e
    · exact Or.inl equal
    have bounds : D≤d ∧ D≤e := by
      rcases lt_or_gt_of_ne equal with lt | lt
      · have h := lower lt same
        exact ⟨h,by omega⟩
      · have h := lower lt (flip same)
        exact ⟨by omega,h⟩
    let i : Fin P := ⟨(d-D)%P,Nat.mod_lt _ positive⟩
    let j : Fin P := ⟨(e-D)%P,Nat.mod_lt _ positive⟩
    have samePhase := apart i j (join (canonical d bounds.1) (join same (flip (canonical e bounds.2))))
    exact Or.inr ⟨bounds.1,bounds.2,congrArg Fin.val samePhase⟩
  · rintro (rfl | ⟨hd,he,equal⟩)
    · exact fun _ _ => rfl
    · have from_d := flip (canonical d hd)
      rw [equal] at from_d
      exact join from_d (canonical e he)

private def twoRead (d : ℕ) : Bool × Bool :=
  ((row (d+3)).testBit 3,(row (d+8)).testBit 8)

private def threeRead (d : ℕ) : (Bool × Bool) × Bool :=
  (twoRead d,(row (d+29)).testBit 29)

private theorem two_read_eq {d e R : ℕ} (bound : 8≤R) (h : Prefix d e R) :
    twoRead d=twoRead e := by
  apply Prod.ext
  · exact (reading d 3).trans ((h 3 (by omega)).trans (reading e 3).symm)
  · exact (reading d 8).trans ((h 8 bound).trans (reading e 8).symm)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
private theorem phases4 : ∀ i j : Fin 4, twoRead (3+i.val)=twoRead (3+j.val) → i=j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
private theorem phases8 : ∀ i j : Fin 8, threeRead (105+i.val)=threeRead (105+j.val) → i=j := by
  decide +kernel

/-- Through age 28 there are three unrepeated western records followed by
four cyclic records. Through age 399 there are 105 unrepeated records
followed by eight cyclic records. These equivalences include the origin. -/
theorem all_collisions (d e : ℕ) :
    (Prefix d e 28 ↔ d=e ∨ 3≤d ∧ 3≤e ∧ d ≡ e [MOD 4]) ∧
    (Prefix d e 399 ↔ d=e ∨ 105≤d ∧ 105≤e ∧ d ≡ e [MOD 8]) := by
  have four := structure_of_onset 3 4 28 (by decide) (fun n => (first_plateau n).1)
    (fun i j h => phases4 i j (two_read_eq (by decide) h)) d e
  have eight := structure_of_onset 105 8 399 (by decide) (fun n => (first_plateau n).2)
    (fun i j h => phases8 i j (Prod.ext (two_read_eq (by decide) h)
      ((reading (105+i.val) 29).trans ((h 29 (by decide)).trans (reading (105+j.val) 29).symm)))) d e
  rw [four,eight]
  simp only [Nat.ModEq]
  omega

end W51.WesternCutoffs
