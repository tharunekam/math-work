import W51ForcedArithmeticLines
import W51ForcedWordReduction

/-! Count all periodic driving words together. A period-p word with
q white phases has exactly 2^(k*q) surviving seeds in any translated
block of 2^(k*p) indices on a positive arithmetic progression. Summing
over the words gives a binomial identity, including repeated encodings
of words whose minimal period divides p. -/
namespace W51.ForcedWordCensus

open W51.ForcedArithmeticLines W51.ForcedWordReduction

def zeros (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if z.testBit n then zeros z n else zeros z n+1

private theorem split (w : Nat → Bool) (e h l : Nat) :
    whitesOn w e (h+l)=whitesOn w e h+whitesOn w (e+h) l := by
  induction l with
  | zero => simp [whitesOn]
  | succ l ih =>
    change (if w (e+(h+l)) then whitesOn w e (h+l) else whitesOn w e (h+l)+1)=
      whitesOn w e h+(if w (e+h+l) then whitesOn w (e+h) l else whitesOn w (e+h) l+1)
    rw [←Nat.add_assoc,ih]
    cases w (e+h+l) <;> simp [Nat.add_assoc]

private theorem rotate (w : Nat → Bool) (p : Nat) (period : ∀ i, w (i+p)=w i) (e : Nat) :
    whitesOn w e p=whitesOn w 0 p := by
  have one (x : Nat) : whitesOn w x 1=(if w x then 0 else 1) := by simp [whitesOn]
  induction e with
  | zero => rfl
  | succ e ih =>
    have h := split w e 1 p
    rw [Nat.add_comm 1 p,split w e p 1] at h
    simp only [one,period e] at h
    omega

private theorem many (w : Nat → Bool) (p : Nat) (period : ∀ i, w (i+p)=w i) (e k : Nat) :
    whitesOn w e (k*p)=k*whitesOn w 0 p := by
  induction k with
  | zero => simp [whitesOn]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,split,ih,rotate w p period (e+k*p)]

private theorem digits (p z h : Nat) (bound : h≤p) :
    whitesOn (digit p z) 0 h=zeros z h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [whitesOn,zeros,Nat.zero_add,digit,Nat.mod_eq_of_lt (show h<p by omega),
      ih (by omega)]

def survivors (p z a e m k : Nat) :=
  total (fun i => (keep (digit p z) (a+(2^e*m)*i) e (k*p)).toNat) (2^(k*p))

/-- Exact avoidance count for a single word, independently of the
initial phase e, the base a and the odd part m of the sampling stride. -/
theorem one_word (p z a e m k : Nat) (odd : m%2=1) :
    survivors p z a e m k=2^(k*zeros z p) := by
  have periodic (t : Nat) : digit p z (t+p)=digit p z t := by simp [digit,Nat.add_mod_right]
  rw [survivors,exact_interval _ _ _ _ _ odd,many _ p periodic,digits p z p (Nat.le_refl _)]

private theorem low (p z h : Nat) (inside : h≤p) :
    zeros (2^p+z) h=zeros z h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [zeros,Nat.testBit_two_pow_add_gt (show h<p by omega),ih (by omega)]

private theorem pair (p k z : Nat) (small : z<2^p) :
    2^(k*zeros z (p+1))+2^(k*zeros (2^p+z) (p+1))=
      (2^k+1)*2^(k*zeros z p) := by
  have off := Nat.testBit_lt_two_pow small
  simp only [zeros,Nat.testBit_two_pow_add_eq,off,low p z p (Nat.le_refl _)]
  simp [Nat.mul_succ,Nat.pow_add,Nat.add_mul,Nat.mul_comm]

private theorem binomial (p k : Nat) :
    total (fun z => 2^(k*zeros z p)) (2^p)=(2^k+1)^p := by
  induction p with
  | zero => simp [total,zeros]
  | succ p ih =>
    let f (z : Nat) := 2^(k*zeros z (p+1))
    let g (z : Nat) := 2^(k*zeros z p)
    have eq := total_pairs f (fun z => f (2^p+z)) g (2^k+1) (2^p)
      (fun z small => pair p k z small)
    change total f (2^(p+1))=_
    rw [show 2^(p+1)=2^p+2^p by rw [Nat.pow_succ]; omega,total_add,eq]
    change (2^k+1)*total (fun z => 2^(k*zeros z p)) (2^p)=_
    rw [ih,Nat.pow_succ,Nat.mul_comm]

/-- Exact count of (driving word, surviving seed) pairs. All
2^p encoded words are counted, including the all-white word. -/
theorem full_census (p a e m k : Nat) (odd : m%2=1) :
    total (fun z => survivors p z a e m k) (2^p)=(2^k+1)^p := by
  simp only [one_word p _ a e m k odd]
  exact binomial p k

private theorem empty_word (p : Nat) : zeros 0 p=p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [zeros,ih]

private theorem remove_zero_succ (f : Nat → Nat) (n : Nat) :
    total (fun z => if z=0 then 0 else f z) (n+1)+f 0=total f (n+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total (fun z => if z=0 then 0 else f z) (n+1)+
      (if n+1=0 then 0 else f (n+1))+f 0=total f (n+1)+f (n+1)
    rw [if_neg (by omega : ¬n+1=0)]
    omega

private theorem remove_zero (f : Nat → Nat) (n : Nat) (positive : 0<n) :
    total (fun z => if z=0 then 0 else f z) n+f 0=total f n := by
  cases n with
  | zero => omega
  | succ n => exact remove_zero_succ f n

/-- Removing the all-white forcing word leaves exactly
(2^k+1)^p-2^(k*p) pairs of a nonzero driving word and an initial
row that has no witness in the tested k periods. -/
theorem nonwhite_census (p a e m k : Nat) (odd : m%2=1) :
    total (fun z => if z=0 then 0 else survivors p z a e m k) (2^p)+2^(k*p)=(2^k+1)^p := by
  have eq := remove_zero (fun z => survivors p z a e m k) (2^p) (Nat.two_pow_pos _)
  rw [one_word p 0 a e m k odd,empty_word,full_census p a e m k odd] at eq
  exact eq

#print axioms one_word
#print axioms full_census
#print axioms nonwhite_census
end W51.ForcedWordCensus
