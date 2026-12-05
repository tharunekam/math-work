module
prelude
public import SlowMinorantRanks

@[expose] public section
namespace Erdos41.SlowMinorantConverse
open SlowMinorant SlowMinorantRanks

private theorem sep {s : Nat → Nat} (inc : ∀n,s n<s (n+1)) {i j : Nat} (le : i≤j) :
    s i+(j-i)≤s j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    simp
  | succ j ih =>
    by_cases h : i=j+1
    · subst i; simp
    · have prev := ih (show i≤j by omega)
      have step := inc j
      omega

private theorem rank (s : Nat → Nat) (inc : ∀n,s n<s (n+1)) (i : Nat) : i≤s i := by
  have h := sep inc (i:=0) (j:=i) (Nat.zero_le i)
  omega

/-- A regular selected sequence controls the excess of every original
interval. The two crossings count selected ranks in the interval. -/
theorem necessary {t s : Nat → Nat} {B : Nat} (mon : ∀n,t n≤t (n+1))
    (inc : ∀n,s n<s (n+1)) (lower : ∀n,B*n≤t (s n))
    (upper : Sublinear (fun n => t (s n)-B*n)) :
    Sublinear (fun j => t j-envelope t B j) := by
  apply (sublinear_iff t B).2
  let k := fun v : Nat => firstHit s (v+1)
  have hit (v : Nat) : v+1≤s (k v) ∧ ∀h,v+1≤s h → k v≤h :=
    hit_spec ⟨v+1,rank s inc (v+1)⟩
  have before (v : Nat) (h : 0<k v) : s (k v-1)≤v := by
    by_cases bad : v+1≤s (k v-1)
    · have e := (hit v).2 _ bad
      omega
    · omega
  have count (i j : Nat) (le : i≤j) : k j≤k i+(j-i) := by
    by_cases done_ : k j≤k i
    · omega
    · have hi := (hit i).1
      have hj := before j (by omega)
      have many := sep inc (i:=k i) (j:=k j-1) (by omega)
      omega
  intro q
  obtain ⟨C,cap⟩ := upper q
  refine ⟨1+C+q*B,fun i j le => ?_⟩
  have eq : k j≤j+1 := (hit j).2 _ (rank s inc (j+1))
  have high := mono mon (i:=j) (j:=s (k j)) (by have h := (hit j).1; omega)
  have low : B*(k i-1)≤t i := by
    by_cases h : 0<k i
    · exact Nat.le_trans (lower _) (mono mon (before i h))
    · rw [show k i-1=0 by omega,Nat.mul_zero]
      exact Nat.zero_le _
  have counts := count i j le
  have totals := Nat.mul_le_mul_left B (show k j≤(k i-1)+(j-i)+1 by omega)
  rw [Nat.mul_succ,Nat.mul_add] at totals
  have exp : t j-(t i+(j-i)*B)≤(t (s (k j))-B*(k j))+B := by
    rw [Nat.mul_comm (j-i) B]
    omega
  have scaled := Nat.mul_le_mul_left q exp
  rw [Nat.mul_add] at scaled
  have e : q*(t (s (k j))-B*(k j))≤k j+C := cap (k j)
  omega

theorem iff_selected {t : Nat → Nat} (mon : ∀n,t n≤t (n+1)) (linear : LowerLinear t) :
    (∃L,Sublinear (fun j => t j-envelope t L j)) ↔
    ∃B : Nat,0<B ∧ ∃s : Nat → Nat,(∀n,s n<s (n+1)) ∧ (∀n,B*n≤t (s n)) ∧
      Sublinear (fun n => t (s n)-B*n) := by
  constructor
  · rintro ⟨L,lag⟩
    exact ⟨L+1,Nat.succ_pos _,select mon linear lag⟩
  · rintro ⟨B,_,s,inc,lo,hi⟩
    exact ⟨B,necessary mon inc lo hi⟩

end Erdos41.SlowMinorantConverse
#print axioms Erdos41.SlowMinorantConverse.necessary
#print axioms Erdos41.SlowMinorantConverse.iff_selected
