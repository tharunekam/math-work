module

prelude
public import CoreDivisorAvoidance
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.Core.Gap443
open Nat

private def append {k m : Nat} (f : Fin k → Fin m) (a : Fin m) (i : Fin (k+1)) : Fin m :=
  if hi : i.val < k then f ⟨i.val,hi⟩ else a

private theorem append_injective {k m : Nat} (f : Fin k → Fin m) (a : Fin m)
    (inj : ∀ i j, f i=f j → i=j) (fresh : ∀ i, f i≠a) :
    ∀ i j, append f a i=append f a j → i=j := by
  intro i j eq
  apply Fin.eq_of_val_eq
  rcases Classical.em (i.val<k) with hi|hi <;> rcases Classical.em (j.val<k) with hj|hj
  · simp only [append,dif_pos hi,dif_pos hj] at eq
    exact congrArg (fun q : Fin k => q.val) (inj _ _ eq)
  · simp only [append,dif_pos hi,dif_neg hj] at eq
    exact False.elim (fresh _ eq)
  · simp only [append,dif_neg hi,dif_pos hj] at eq
    exact False.elim (fresh _ eq.symm)
  · have ib := i.isLt
    have jb := j.isLt
    omega

private theorem plus_two {k m : Nat} (f : Fin k → Fin m) (a b : Fin m)
    (inj : ∀ i j, f i=f j → i=j) (fa : ∀ i, f i≠a) (fb : ∀ i, f i≠b) (diff : a≠b) :
    k+2 ≤ m := by
  have fb' (i : Fin (k+1)) : append f a i ≠ b := by
    rcases Classical.em (i.val<k) with hi|hi
    · simpa only [append,dif_pos hi] using fb ⟨i.val,hi⟩
    · simpa only [append,dif_neg hi] using diff
  exact fin_width (append (append f a) b)
    (append_injective _ _ (append_injective _ _ inj fa) fb')

private theorem shared {a b d : Nat} (cop : Coprime a b) (more : 1<d)
    (l : d∣a) (r : d∣b) : False := by
  have z := Nat.dvd_gcd l r
  rw [cop.gcd_eq_one] at z
  have e := Nat.eq_one_of_dvd_one z
  omega

def values : Array Nat := #[41,269,271,353,379,397,421,431,433,439,201,415,413,209,253,437]
def stamps : Array (Nat × Nat) :=
  #[(13,7),(5,7),(4,7),(11,2),(10,4),(8,5),(7,4),(4,4),(2,4),(4,2),(13,4),(4,5),(5,5),(13,2),(8,7),(5,2)]
def val (i : Fin 16) := values[i.val]!
def mainIndex (i : Fin 13) : Fin 16 := ⟨i.val, by omega⟩
def mainVal (i : Fin 13) : Nat := val (mainIndex i)

private theorem real_data : ∀ i : Fin 16,
    let s := stamps[i.val]!.1
    let t := stamps[i.val]!.2
    2≤s ∧ 2≤t ∧ (fib s%2=1 ∨ fib t%2=1) ∧ fib s+fib t^2=443-val i ∧
    3≤val i ∧ val i%2=1 ∧ 443-(443-val i)=val i := by decide +kernel

private theorem main_coprime : ∀ i j : Fin 13, i≠j → Coprime (mainVal i) (mainVal j) := by
  decide +kernel
private theorem tail_coprime : ∀ i : Fin 13,
    Coprime (mainVal i) 209 ∧ Coprime (mainVal i) 253 ∧ Coprime (mainVal i) 437 := by
  decide +kernel

/-- No fourteen prescribed integers greater than one hit all genuine odd residuals at 443. -/
theorem avoids_fourteen : Avoids 14 443 := by
  intro d big
  apply Classical.byContradiction
  intro blocked
  have hit (i : Fin 16) : ∃ j, d j∣val i := by
    apply Classical.byContradiction
    intro none
    obtain ⟨s,t,odd,eq,size,par,sub⟩ := real_data i
    have elig : Eligible (443-val i) := ⟨_,_,s,t,odd,eq⟩
    apply blocked
    refine ⟨443-val i,elig,?_,?_,?_⟩
    · simpa only [sub] using size
    · simpa only [sub] using par
    · intro j hj
      exact none ⟨j,by simpa only [sub] using hj⟩
  let f (i : Fin 13) := Classical.choose (hit (mainIndex i))
  have first (i : Fin 13) : d (f i) ∣ mainVal i := Classical.choose_spec (hit (mainIndex i))
  have inj (i j : Fin 13) (e : f i=f j) : i=j := by
    apply Classical.byContradiction
    intro ne
    exact shared (main_coprime i j ne) (big (f i)) (first i) (by simpa only [e] using first j)
  obtain ⟨a,ha'⟩ := hit 13
  obtain ⟨b,hb'⟩ := hit 14
  obtain ⟨c,hc'⟩ := hit 15
  have ha : d a∣209 := ha'
  have hb : d b∣253 := hb'
  have hc : d c∣437 := hc'
  have disj (i : Fin 13) (j : Fin 14) (v : Nat) (cop : Coprime (mainVal i) v)
      (dvd : d j∣v) : f i≠j := by
    intro e
    exact shared cop (big (f i)) (first i) (by simpa only [e] using dvd)
  have fa (i : Fin 13) := disj i a 209 (tail_coprime i).1 ha
  have fb (i : Fin 13) := disj i b 253 (tail_coprime i).2.1 hb
  have fc (i : Fin 13) := disj i c 437 (tail_coprime i).2.2 hc
  rcases Classical.em (a=b) with ab|ab
  · rcases Classical.em (a=c) with ac|ac
    · have hab : d a∣Nat.gcd 209 253 := Nat.dvd_gcd ha (by simpa only [ab] using hb)
      have all : d a∣Nat.gcd (Nat.gcd 209 253) 437 := Nat.dvd_gcd hab (by simpa only [ac] using hc)
      have one : d a∣1 := all
      have small := Nat.eq_one_of_dvd_one one
      have large := big a
      omega
    · have bound := plus_two f a c inj fa fc ac
      omega
  · have bound := plus_two f a b inj fa fb ab
    omega

#print axioms avoids_fourteen
end A154258.ResidueCertificate.Core.Gap443
