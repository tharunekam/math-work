module
prelude
public import FrontierLookaheadMonotone
public import CubicLimitMembership

@[expose] public section
namespace Erdos41.FrontierMindChanges

private theorem scan_le (p : Nat → Bool) (fuel lo : Nat) :
    FrontierApproximation.firstFrom p fuel lo≤lo+fuel := by
  induction fuel generalizing lo with
  | zero => simp [FrontierApproximation.firstFrom]
  | succ n ih =>
    cases keep : p lo with
    | true => simp [FrontierApproximation.firstFrom,keep]
    | false =>
      have smaller := ih (lo+1)
      simp only [FrontierApproximation.firstFrom,keep,Bool.false_eq_true,↓reduceIte]
      omega

/-- The additional digit includes the sentinel for a failed search. -/
def radix (d : Nat → Nat) (depth n : Nat) := d (depth+n+1)+2

private theorem digit_lt (d : Nat → Nat) (depth : Nat) (r : List Nat) (h n : Nat) :
    FrontierLimitPath.guess d depth r h n<radix d depth n := by
  unfold FrontierLimitPath.guess FrontierApproximation.first radix
  have b := scan_le (FrontierApproximation.accepts d (depth+n) (FrontierLimitPath.rows d depth r h n) h)
    (d (depth+n+1)+1) 0
  omega

/-- Number of possible bounded approximating prefixes, including sentinels. -/
def capacity (d : Nat → Nat) (depth : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => capacity d depth n * radix d depth n

/-- Mixed-radix integer encoding the successive finite-lookahead decisions. -/
def score (d : Nat → Nat) (depth : Nat) (r : List Nat) (h : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => score d depth r h n * radix d depth n + FrontierLimitPath.guess d depth r h n

private theorem separated {a b base x y : Nat} (ab : a<b) (digit : x<base) :
    a*base+x<b*base+y := by
  calc
    a*base+x < a*base+base := Nat.add_lt_add_left digit _
    _ = (a+1)*base := (Nat.succ_mul _ _).symm
    _ ≤ b*base := Nat.mul_le_mul_right _ ab
    _ ≤ b*base+y := Nat.le_add_right _ _

theorem score_lt (d : Nat → Nat) (depth : Nat) (r : List Nat) (h n : Nat) :
    score d depth r h n<capacity d depth n := by
  induction n with
  | zero => exact (by decide : 0<1)
  | succ n ih =>
    simpa only [score,capacity,Nat.add_zero] using
      (separated (y:=0) ih (digit_lt d depth r h n))

/-- Increasing the lookahead increases the encoded prefix whenever the row
changes, even if there is no infinite path from the initial seed. -/
theorem score_mono (d : Nat → Nat) (depth : Nat) (r : List Nat) {h k : Nat} (hk : h≤k) (n : Nat) :
    score d depth r h n≤score d depth r k n ∧
    (score d depth r h n=score d depth r k n →
      FrontierLimitPath.rows d depth r h n=FrontierLimitPath.rows d depth r k n) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | succ n ih =>
    by_cases eq : score d depth r h n=score d depth r k n
    · have same := ih.2 eq
      have digit := FrontierLookaheadMonotone.first_difference d depth r hk n same
      simp only [score,eq]
      refine ⟨Nat.add_le_add_left digit _,?_⟩
      intro digits
      have ev := Nat.add_left_cancel digits
      change FrontierLimitPath.guess d depth r h n::FrontierLimitPath.rows d depth r h n=
        FrontierLimitPath.guess d depth r k n::FrontierLimitPath.rows d depth r k n
      rw [ev,same]
    · have inc := separated (y:=FrontierLimitPath.guess d depth r k n)
        (Nat.lt_of_le_of_ne ih.1 eq) (digit_lt d depth r h n)
      exact ⟨Nat.le_of_lt inc,fun e => False.elim (Nat.ne_of_lt inc e)⟩

/-- Number of changes of a sampled observable up to a finite horizon. -/
def changes {α : Type} [DecidableEq α] (sample : Nat → α) : Nat → Nat
  | 0 => 0
  | h+1 => changes sample h + if sample h=sample (h+1) then 0 else 1

theorem observed_lt {α : Type} [DecidableEq α] (d : Nat → Nat) (depth : Nat) (r : List Nat)
    (n : Nat) (observe : List Nat → α) (H : Nat) :
    changes (fun h => observe (FrontierLimitPath.rows d depth r h n)) H<capacity d depth n := by
  let sample := fun h => observe (FrontierLimitPath.rows d depth r h n)
  have counted (h : Nat) : changes sample h≤score d depth r h n := by
    induction h with
    | zero => exact Nat.zero_le _
    | succ h ih =>
      have m := score_mono d depth r (Nat.le_succ h) n
      by_cases eq : sample h=sample (h+1)
      · simpa [changes,eq] using (Nat.le_trans ih m.1)
      · have ne : score d depth r h n≠score d depth r (h+1) n := fun e => eq (congrArg observe (m.2 e))
        have lt := Nat.lt_of_le_of_ne m.1 ne
        simp only [changes,eq,↓reduceIte]
        exact Nat.le_trans (Nat.succ_le_succ ih) lt
  exact Nat.lt_of_le_of_lt (counted H) (score_lt d depth r H n)

private theorem mem_rows (d : Nat → Nat) (h n x : Nat) :
    x∈FrontierLimitPath.rows d 0 [] h n ↔ ∃i,i<n ∧ FrontierLimitPath.guess d 0 [] h i=x := by
  induction n with
  | zero => simp [FrontierLimitPath.rows]
  | succ n ih =>
    change x∈(FrontierLimitPath.guess d 0 [] h n::FrontierLimitPath.rows d 0 [] h n) ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (eq | ⟨i,lt,atI⟩)
      · exact ⟨n,Nat.lt_succ_self _,eq.symm⟩
      · exact ⟨i,Nat.lt_trans lt (Nat.lt_succ_self _),atI⟩
    · rintro ⟨i,lt,atI⟩
      by_cases eq : i=n
      · exact Or.inl (eq ▸ atI.symm)
      · exact Or.inr ⟨i,by omega,atI⟩

private theorem observable (D x : Nat) : (fun h => CubicLimitMembership.memberGuess D h x) =
    fun h => decide (x∈FrontierLimitPath.rows (fun t => D*t^3) 0 [] h (x+1)) := by
  funext h
  have iff : CubicLimitMembership.memberGuess D h x=true ↔
      decide (x∈FrontierLimitPath.rows (fun t => D*t^3) 0 [] h (x+1))=true := by
    simp only [CubicLimitMembership.memberGuess,List.any_eq_true,List.mem_range,decide_eq_true_eq,mem_rows]
  cases a : CubicLimitMembership.memberGuess D h x <;>
    cases b : decide (x∈FrontierLimitPath.rows (fun t => D*t^3) 0 [] h (x+1)) <;> simp_all

/-- The number of changes in the total computable approximation to membership
at input x has an explicit bound independent of the horizon. -/
theorem member_bound (D x H : Nat) :
    changes (fun h => CubicLimitMembership.memberGuess D h x) H<capacity (fun t => D*t^3) 0 (x+1) := by
  rw [observable D x]
  exact observed_lt (fun t => D*t^3) 0 [] (x+1) (fun row => decide (x∈row)) H

/-- Bounded global finite minimax gives an infinite cubic B₃ witness with a
computably bounded number of mind changes for every membership query. -/
theorem cubic_witness
    (bounded : ∃D : Nat,∀n,FrontierMinimax.numerator (FrontierRationalMinimax.common n) n≤
      D*FrontierRationalMinimax.common n) :
    ∃(D : Nat) (f : Nat → Nat), (∀i j,i<j → f i<f j) ∧ (∀i,f i≤D*(i+1)^3) ∧
      PrefixTransplant.B3 (fun a => ∃i,f i=a) ∧
      (∀N,∃H,∀h,H≤h → ∀x,x≤N → (CubicLimitMembership.memberGuess D h x=true ↔ ∃i,f i=x)) ∧
      ∀x H,changes (fun h => CubicLimitMembership.memberGuess D h x) H<capacity (fun t => D*t^3) 0 (x+1) := by
  obtain ⟨D,f,strict,lim,valid,stable⟩ := CubicLimitMembership.cubic_witness bounded
  exact ⟨D,f,strict,lim,valid,stable,member_bound D⟩

end Erdos41.FrontierMindChanges
#print axioms Erdos41.FrontierMindChanges.observed_lt
#print axioms Erdos41.FrontierMindChanges.member_bound
#print axioms Erdos41.FrontierMindChanges.cubic_witness
