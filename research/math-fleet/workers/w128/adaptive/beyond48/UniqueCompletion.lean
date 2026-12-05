import Extrema
import SpanBounds

namespace FourTermInterval.DensitySweep.UniqueCompletion
open Extrema

structure Exclusion where
  pos : Nat
  a : Nat
  d : Nat

def Exclusion.terms (r : Exclusion) := [r.a,r.a+r.d,r.a+2*r.d,r.a+3*r.d]

def valid (base : List Nat) (r : Exclusion) :=
  decide (0<r.d ∧ r.a+3*r.d<45) && r.terms.all (fun j => j==r.pos || base.contains j)

private theorem omitted {s : Nat → Bool} (free : Free s 45) (base : List Nat)
    (known : ∀ j∈base,s j=true) (r : Exclusion) (ok : valid base r=true) : s r.pos=false := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Bool.eq_false_iff.mpr
  intro yes
  have all (j : Nat) (hj : j∈r.terms) : s j=true := by
    have e := List.all_eq_true.mp ok.2 j hj
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at e
    rcases e with e | e
    · exact e ▸ yes
    · exact known j e
  apply free r.a r.d ok.1.1 ok.1.2
  · exact all _ (by simp [Exclusion.terms])
  · exact all _ (by simp [Exclusion.terms])
  · exact all _ (by simp [Exclusion.terms])
  · exact all _ (by simp [Exclusion.terms])

private theorem count_mono_on (s t : Nat → Bool) (a n : Nat)
    (sub : ∀ j<n,s (a+j)=true → t (a+j)=true) : count s a n ≤ count t a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have tail := ih (a+1) (fun j hj => by
      have z := sub (j+1) (by omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using z)
    have head := sub 0 (by omega)
    simp only [Nat.add_zero] at head
    cases x : s a <;> cases y : t a <;> simp_all [count] <;> omega

private theorem mask_congr_on (s t : Nat → Bool) (a n : Nat)
    (eq : ∀ j<n,s (a+j)=t (a+j)) : mask s a n = mask t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have tail := ih (a+1) (fun j hj => by
      have z := eq (j+1) (by omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using z)
    have head := eq 0 (by omega)
    simp only [Nat.add_zero] at head
    simp only [mask,head,tail]

def coverage (m miss : Nat) (base : List Nat) (rows : List Exclusion) :=
  rows.all (valid base) &&
  (List.range 45).all (fun i => m.testBit i || rows.any (fun r => r.pos==i)) &&
  (List.range 45).all (fun i => !(m.testBit i) || i==miss || base.contains i)

theorem completes {s : Nat → Bool} (free : Free s 45) (base : List Nat)
    (known : ∀ i∈base,s i=true) (m miss : Nat) (rows : List Exclusion)
    (ok : coverage m miss base rows=true) (size : count base.contains 0 45=23)
    (code : mask m.testBit 0 45=m) (many : 24≤count s 0 45) : mask s 0 45=m := by
  simp only [coverage,Bool.and_eq_true] at ok
  have sub (i : Nat) (hi : i<45) (yes : s i=true) : m.testBit i=true := by
    have p := List.all_eq_true.mp ok.1.2 i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at p
    rcases p with good | ⟨r,hr,hrp⟩
    · exact good
    · have no := omitted free base known r (List.all_eq_true.mp ok.1.1 r hr)
      exact Bool.noConfusion (no.symm.trans (hrp ▸ yes))
  have lift (i : Nat) (hi : i<45) (present : m.testBit i=true) : i=miss ∨ i∈base := by
    have h := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
    simpa [present] using h
  have selected : s miss=true := by
    cases e : s miss with
    | true => rfl
    | false =>
      have enough : count s 0 45 ≤ count base.contains 0 45 := by
        apply count_mono_on
        intro j hj chosen
        simp only [Nat.zero_add] at chosen ⊢
        rcases lift j hj (sub j hj chosen) with rfl | hm
        · exact Bool.noConfusion (e.symm.trans chosen)
        · exact List.contains_iff_mem.mpr hm
      omega
  rw [← code]
  apply mask_congr_on
  intro j hj
  simp only [Nat.zero_add]
  cases sj : s j <;> cases mj : m.testBit j <;> try rfl
  · rcases lift j hj mj with rfl | hm
    · exact Bool.noConfusion (sj.symm.trans selected)
    · exact Bool.noConfusion (sj.symm.trans (known j hm))
  · exact (sub j hj sj).symm.trans mj

end FourTermInterval.DensitySweep.UniqueCompletion
