module
prelude
public import Init
public import ListTripleBridge

@[expose] public section
namespace Erdos41.CubicPriceFrequency

def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + if p n then 1 else 0

def good (a : Nat → Nat) (C i : Nat) : Bool := decide (a i≤C*(i+1)^3)

def StrictRow (a : Nat → Nat) : Prop :=
  (∀i j,i<j → a i<a j) ∧ ListTripleBridge.Unique (fun x => ∃i,a i=x)

/-- No increasing B₃ enumeration is globally dominated by a cubic
with a fixed coefficient on the one-based ranks. -/
def NoCubicBound : Prop :=
  ∀a : Nat → Nat,StrictRow a → ∀C : Nat,∃i,C*(i+1)^3<a i

/-- For every coefficient and every accuracy, arbitrarily long prefixes
contain at most the stated reciprocal fraction of ranks meeting the ceiling. -/
def FullUpperProportion : Prop :=
  ∀a : Nat → Nat,StrictRow a → ∀C K N : Nat,
    ∃n,N≤n ∧ 0<n ∧ K*count (good a C) n≤n

private theorem count_mono (p : Nat → Bool) (a b : Nat) (h : a≤b) :
    count p a≤count p b := by
  induction b with
  | zero =>
    have eq : a=0 := by omega
    subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a=b+1
    · subst a; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem select_rank (p : Nat → Bool) (n k : Nat) (h : k<count p n) :
    ∃i,i<n ∧ count p i=k ∧ p i=true := by
  induction n with
  | zero => change k<0 at h; omega
  | succ n ih =>
    by_cases earlier : k<count p n
    · obtain ⟨i,lt,numbered,hit⟩ := ih earlier
      exact ⟨i,by omega,numbered,hit⟩
    · cases bit : p n with
      | false => simp only [count,bit,Bool.false_eq_true,if_false,Nat.add_zero] at h
                 exact False.elim (earlier h)
      | true =>
        have last : count p n=k := by simp [count,bit] at h; omega
        exact ⟨n,Nat.lt_succ_self _,last,bit⟩

private theorem all_count (p : Nat → Bool) (all : ∀i,p i=true) (n : Nat) :
    count p n=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count,all,ih]

/-- The unbounded cubic-price formulation is equivalent to upper natural
density one of the violating ranks at every prescribed coefficient. -/
theorem equivalence : NoCubicBound ↔ FullUpperProportion := by
  constructor
  · intro root a row C K N
    by_cases zero : K=0
    · exact ⟨N+1,by omega,by omega,by simp [zero]⟩
    apply Classical.byContradiction
    intro failure
    have kp : 0<K := by omega
    have many (n : Nat) (late : N≤n) (pos : 0<n) : n<K*count (good a C) n := by
      by_cases yes : K*count (good a C) n≤n
      · exact False.elim (failure ⟨n,late,pos,yes⟩)
      · omega
    have chooseRank (k : Nat) : ∃i,i<K*(k+N+1) ∧ count (good a C) i=k ∧ good a C i=true := by
      have large : k+N+1≤K*(k+N+1) := Nat.le_mul_of_pos_left _ kp
      have dense := many (K*(k+N+1)) (by omega) (by omega)
      have lt := Nat.lt_of_mul_lt_mul_left dense
      exact select_rank (good a C) _ k (by omega)
    let idx (k : Nat) := Classical.choose (chooseRank k)
    have numbered (k : Nat) : idx k<K*(k+N+1) ∧ count (good a C) (idx k)=k ∧ good a C (idx k)=true :=
      Classical.choose_spec (chooseRank k)
    let b (k : Nat) := a (idx k)
    have subset (x : Nat) (h : ∃k,b k=x) : ∃i,a i=x := by
      obtain ⟨k,e⟩ := h
      exact ⟨idx k,e⟩
    have newRow : StrictRow b := by
      constructor
      · intro i j ij
        apply row.1
        by_cases reverse : idx j≤idx i
        · have ordered := count_mono (good a C) _ _ reverse
          rw [(numbered j).2.1,(numbered i).2.1] at ordered
          omega
        · omega
      · intro xs ys xa ya xl yl eq
        exact row.2 xs ys (fun x h => subset x (xa x h)) (fun x h => subset x (ya x h)) xl yl eq
    obtain ⟨k,viol⟩ := root b newRow (C*(K*(N+1))^3)
    have cap : a (idx k)≤C*(idx k+1)^3 := of_decide_eq_true (numbered k).2.2
    have small : k+N+1≤(N+1)*(k+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    have rank : idx k+1≤(K*(N+1))*(k+1) := by
      rw [Nat.mul_assoc]
      exact Nat.le_trans (numbered k).1 (Nat.mul_le_mul_left _ small)
    have upper := Nat.le_trans cap (Nat.mul_le_mul_left C (Nat.pow_le_pow_left rank 3))
    rw [Nat.mul_pow,←Nat.mul_assoc] at upper
    exact Nat.not_lt_of_ge upper viol
  · intro density a row C
    apply Classical.byContradiction
    intro no
    have all (i : Nat) : good a C i=true := by
      apply decide_eq_true
      by_cases bound : a i≤C*(i+1)^3
      · exact bound
      · exact False.elim (no ⟨i,by omega⟩)
    obtain ⟨n,_,pos,few⟩ := density a row C 2 1
    rw [all_count _ all] at few
    omega

end Erdos41.CubicPriceFrequency
#print axioms Erdos41.CubicPriceFrequency.equivalence
