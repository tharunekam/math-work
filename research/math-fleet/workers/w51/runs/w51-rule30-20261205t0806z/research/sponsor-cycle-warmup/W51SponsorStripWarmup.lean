import Ruliology.CellularAutomata.Rule30RunEnvelopes

/-! At width K the original cyclic strip checker saturates after at most
2^K - 1 complete periods. Its reachable masks start with all 2^K states,
decrease by inclusion and remain nonempty. The finite bound is uniform
in the input word and its period length. -/
namespace W51.SponsorStripWarmup

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30RunEnvelopes

private def orbit (K : Nat) (w : List Bool) (n : Nat) := iterW K w n (fullSet K)

private theorem back_step (K : Nat) (w : List Bool) (n A : Nat) :
    iterW K w (n+1) A = applyWord K w (iterW K w n A) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => exact ih (applyWord K w A)

private theorem next (K : Nat) (w : List Bool) (n : Nat) :
    orbit K w (n+1) = applyWord K w (orbit K w n) := back_step K w n _

private theorem descends (K : Nat) (w : List Bool) (n : Nat) :
    Sub (orbit K w (n+1)) (orbit K w n) := by
  induction n with
  | zero => exact word_full K w
  | succ n ih =>
    have projected := word_mono K ih w
    simpa only [←next K w (n+1),←next K w n] using projected

private theorem later (K : Nat) (w : List Bool) (n a : Nat) :
    Sub (orbit K w (n+a)) (orbit K w n) := by
  induction a with
  | zero => exact sub_refl _
  | succ a ih => exact fun x hx => ih x (descends K w (n+a) x hx)

private theorem bounded (K : Nat) (w : List Bool) (n : Nat) :
    Sub (orbit K w n) (fullSet K) := by simpa using later K w 0 n

private theorem stationary (K : Nat) (w : List Bool) (n a : Nat)
    (same : orbit K w (n+1) = orbit K w n) : orbit K w (n+a) = orbit K w n := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show n+(a+1)=(n+a)+1 by omega,next,ih,←next,same]

private def count (A : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count A n + (A.testBit n).toNat

private theorem bit_facts : ∀ a b : Bool, (a=true → b=true) →
    a.toNat≤b.toNat ∧ (a.toNat=b.toNat → a=b) := by decide

private theorem count_le (A n : Nat) : count A n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count]
    have bound : (A.testBit n).toNat≤1 := by cases A.testBit n <;> decide
    omega

private theorem count_mono {A B : Nat} (sub : Sub A B) (n : Nat) : count A n≤count B n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (bit_facts _ _ (sub n)).1

private theorem same_bits {A B : Nat} (sub : Sub A B) (n : Nat) (equal : count A n=count B n) :
    ∀ i, i<n → A.testBit i = B.testBit i := by
  induction n with
  | zero => intro i small; omega
  | succ n ih =>
    change count A n+(A.testBit n).toNat = count B n+(B.testBit n).toNat at equal
    have earlier := count_mono sub n
    have last := bit_facts _ _ (sub n)
    intro i hi
    by_cases top : i=n
    · subst i
      exact last.2 (by omega)
    · exact ih (by omega) i (by omega)

private theorem positive_count {A i : Nat} (yes : A.testBit i=true) (n : Nat) (inside : i<n) :
    0 < count A n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases top : i=n
    · subst i
      rw [yes]
      exact Nat.zero_lt_succ _
    · have old := ih (by omega)
      omega

private theorem nonempty_word (K : Nat) (w : List Bool) {A : Nat}
    (someState : ∃ x, x<2^K ∧ A.testBit x=true) :
    ∃ y, y<2^K ∧ (applyWord K w A).testBit y=true := by
  induction w generalizing A with
  | nil => exact someState
  | cons a w ih =>
    obtain ⟨x,hx,present⟩ := someState
    exact ih ⟨stripStep K a false x,stripStep_lt _ _ _ _,mem_imageAux present false (2^K) hx⟩

private theorem nonempty_orbit (K : Nat) (w : List Bool) (n : Nat) :
    ∃ x, x<2^K ∧ (orbit K w n).testBit x=true := by
  induction n with
  | zero =>
    refine ⟨0,Nat.two_pow_pos K,?_⟩
    change (fullSet K).testBit 0=true
    rw [fullSet,Nat.testBit_two_pow_sub_one,decide_eq_true (Nat.two_pow_pos K)]
  | succ n ih =>
    rw [next]
    exact nonempty_word K w ih

private theorem outside (K : Nat) (w : List Bool) (n i : Nat) (far : 2^K≤i) :
    (orbit K w n).testBit i=false := by
  cases e : (orbit K w n).testBit i with
  | false => rfl
  | true =>
    have high := bounded K w n i e
    rw [fullSet,Nat.testBit_two_pow_sub_one,decide_eq_false (show ¬i<2^K by omega)] at high
    contradiction

private theorem strict_loss (K : Nat) (w : List Bool) (n : Nat)
    (different : orbit K w (n+1) ≠ orbit K w n) :
    count (orbit K w (n+1)) (2^K) < count (orbit K w n) (2^K) := by
  have sub := descends K w n
  have smaller := count_mono sub (2^K)
  by_contra weak
  apply different
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i<2^K
  · exact same_bits sub (2^K) (by omega) i inside
  · rw [outside K w (n+1) i (by omega), outside K w n i (by omega)]

/-- The descending nonempty strip masks reach a fixed point after at most
the number of potential states minus one period iterations. -/
theorem saturated (K : Nat) (w : List Bool) :
    iterW K w ((2^K-1)+1) (fullSet K) = iterW K w (2^K-1) (fullSet K) := by
  let B := 2^K-1
  change orbit K w (B+1)=orbit K w B
  by_contra changed
  have each (i : Nat) (hi : i≤B) : orbit K w (i+1)≠orbit K w i := by
    intro same
    have one := stationary K w i (B-i+1) same
    have previous := stationary K w i (B-i) same
    rw [show i+(B-i+1)=B+1 by omega] at one
    rw [show i+(B-i)=B by omega] at previous
    exact changed (one.trans previous.symm)
  have drops (n : Nat) (hi : n≤B+1) : count (orbit K w n) (2^K)+n ≤ 2^K := by
    induction n with
    | zero => exact count_le _ _
    | succ n ih =>
      have old := ih (by omega)
      have loss := strict_loss K w n (each n (by omega))
      omega
  obtain ⟨x,hx,hit⟩ := nonempty_orbit K w (B+1)
  have positive := positive_count hit (2^K) hx
  have last := drops (B+1) (Nat.le_refl _)
  have len : B+1=2^K := by have := Nat.two_pow_pos K; dsimp [B]; omega
  omega

private def forced (K A : Nat) (w : List Bool) :=
  (List.range w.length).all fun i => w.getD i false ||
    colConst K (applyWord K (w.take i) A) false || colConst K (applyWord K (w.take i) A) true

private theorem cert_forced (K m : Nat) (w : List Bool) :
    stripCert w K m = forced K (orbit K w m) w := by
  have invariant : Sub (applyWord K w (orbit K w m)) (orbit K w m) := by
    rw [←next K w m]
    exact descends K w m
  change (subsetB K (applyWord K w (orbit K w m)) (orbit K w m) && forced K (orbit K w m) w) = _
  rw [subsetB_of_sub invariant,Bool.true_and]

private theorem forced_subset (K : Nat) (w : List Bool) {A B : Nat} (sub : Sub A B)
    (yes : forced K B w=true) : forced K A w=true := by
  simp only [forced,List.all_eq_true,List.mem_range] at yes ⊢
  intro i inside
  have gate := yes i inside
  cases letter : w.getD i false with
  | true => rfl
  | false =>
    rw [letter] at gate
    simp only [Bool.false_or,Bool.or_eq_true] at gate ⊢
    have narrow (bit : Bool) (ok : colConst K (applyWord K (w.take i) B) bit=true) :
        colConst K (applyWord K (w.take i) A) bit=true := by
      apply colConst_of_forall
      apply const_sub (word_mono K sub (w.take i))
      exact (sub_antisymm_and_const_iff_colConst K 0 0 _ bit).2.mpr ok
    exact gate.imp (narrow false) (narrow true)

/-- Existential search over all warmup counts at one width is exactly one
test at the explicit saturation bound. -/
theorem some_warmup_iff (K : Nat) (w : List Bool) :
    (∃ m, stripCert w K m=true) ↔ stripCert w K (2^K-1)=true := by
  constructor
  · rintro ⟨m,accepted⟩
    rw [cert_forced] at accepted ⊢
    have current := accepted
    let B := 2^K-1
    change forced K (orbit K w B) w=true
    change forced K (orbit K w m) w=true at current
    by_cases early : m≤B
    · have sub := later K w m (B-m)
      rw [show m+(B-m)=B by omega] at sub
      exact forced_subset K w sub current
    · have eq := stationary K w B (m-B) (saturated K w)
      rw [show B+(m-B)=m by omega] at eq
      exact eq ▸ current
  · exact fun yes => ⟨2^K-1,yes⟩

#print axioms saturated
#print axioms some_warmup_iff
end W51.SponsorStripWarmup
