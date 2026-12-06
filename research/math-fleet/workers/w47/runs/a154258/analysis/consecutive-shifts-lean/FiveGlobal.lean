import FivePacking
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace A154258.Five

open Nat

/-- No run of five even with the parity hypothesis removed. -/
theorem no_five_large (x : ℕ) (hx : 1000≤x) (all : ∀ i, i<5 → Shift (x+i)) : False := by
  classical
  have witnesses (i : ℕ) : ∃ s t : ℕ, 1<s ∧ 1<t ∧
      (i<5 → fib s+fib t^2 = x+i) := by
    by_cases hi : i<5
    · obtain ⟨s,t,hs,ht,e⟩ := all i hi
      exact ⟨s,t,hs,ht,fun _ => e⟩
    · exact ⟨2,2,by decide,by decide,fun h => False.elim (hi h)⟩
  choose s t hs ht rep using witnesses
  let P (i : ℕ) : Prop := x≤2*fib (s i)
  have cap (i : ℕ) (hi : i<5) : fib (s i)≤x+4 ∧ fib (t i)^2≤x+4 := by
    have e := rep i hi
    omega
  have pos (i : ℕ) : 0<fib (t i) := Nat.fib_pos.mpr (by have := ht i; omega)
  have triple (i j k : ℕ) (hij : i<j) (hjk : j<k) (hk : k<5)
      (eij : s i=s j) (ejk : s j=s k) : False := by
    have wi := rep i (by omega)
    have wj := rep j (by omega)
    have wk := rep k hk
    rw [← eij] at wj
    rw [← ejk, ← eij] at wk
    exact no_three_in_row hij hjk hk (pos i) (pos j) wi wj wk
  have center (i j : ℕ) (hij : i<j) (hj : j<5) (eij : s i=s j) :
      x≤fib (s i)+4 ∧ fib (s i)≤x+4 := by
    have wi := rep i (by omega)
    have wj := rep j hj
    rw [← eij] at wj
    have tiny := repeat_row hij hj (pos i) wi wj
    have one : fib (t i)^2=1 := by simp [tiny.1]
    omega
  have double_center (i j k l : ℕ) (hij : i<j) (hj : j<5) (hkl : k<l) (hl : l<5)
      (eij : s i=s j) (ekl : s k=s l) : s i=s k := by
    have c1 := center i j hij hj eij
    have c2 := center k l hkl hl ekl
    exact close_high_indices hx (hs i) (hs k) c1.1 c1.2 c2.1 c2.2
  apply select_four P
  · intro i j hij hj
    by_cases pi : P i
    · exact Or.inl pi
    by_cases pj : P j
    · exact Or.inr pj
    exfalso
    change ¬x≤2*fib (s i) at pi
    change ¬x≤2*fib (s j) at pj
    have wi := rep i (by omega)
    have wj := rep j hj
    have ci := cap i (by omega)
    have cj := cap j hj
    have si : x≤2*fib (t i)^2 := by omega
    have sj : x≤2*fib (t j)^2 := by omega
    have eij : t i=t j := Nat.le_antisymm
      (square_index_close hx (ht j) sj ci.2) (square_index_close hx (ht i) si cj.2)
    rw [← eij] at wj
    have top := near_ordinary_upper (i:=s i) (j:=s j) (by omega) (by omega)
    have high : 9≤t i := by
      by_contra! h
      have ht21 := Nat.fib_mono (show t i≤8 by omega)
      change fib (t i)≤21 at ht21
      have sq : fib (t i)^2≤441 := by simpa only [pow_two] using Nat.mul_le_mul ht21 ht21
      omega
    have e : fib (t i)^2 = fib (t i-9+9)^2 := by rw [Nat.sub_add_cancel high]
    exact no_five_near_square x (t i-9) (fib (t i)^2) e (by omega) ci.2 all
  · intro a b c d hab hbc hcd hd pa pb pc pd
    have pick {r : ℕ} (hr : r∈[s a,s b,s c,s d]) :
        ∃ i, i<5 ∧ P i ∧ r=s i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h|h|h|h
      · exact ⟨a,by omega,pa,h⟩
      · exact ⟨b,by omega,pb,h⟩
      · exact ⟨c,by omega,pc,h⟩
      · exact ⟨d,hd,pd,h⟩
    apply four_labels (a:=s a) (b:=s b) (c:=s c) (d:=s d)
    · intro r hr v hv
      obtain ⟨i,hi,_,rfl⟩ := pick hr
      obtain ⟨j,_,pj,rfl⟩ := pick hv
      exact major_indices_close hx (hs j) pj (cap i hi).1
    · rintro ⟨e,f⟩
      exact triple a b c hab hbc (by omega) e f
    · rintro ⟨e,f⟩
      exact triple a b d hab (by omega) hd e f
    · rintro ⟨e,f⟩
      exact triple a c d (by omega) hcd hd e f
    · rintro ⟨e,f⟩
      exact triple b c d hbc hcd hd e f
    · exact double_center a b c d hab (by omega) hcd hd
    · exact double_center a c b d (by omega) (by omega) (by omega) hd
    · exact double_center a d b c (by omega) hd hbc (by omega)

theorem five_shifts_iff (x : ℕ) :
    (∀ i, i<5 → Shift (x+i)) ↔ x=2 ∨ x=3 := by
  constructor
  · intro all
    by_cases small : x<1000
    · exact bounded_starts small all
    · exact False.elim (no_five_large x (by omega) all)
  · intro e i hi
    exact (eligible_small (show 2≤x+i by omega) (show x+i≤7 by omega)).shift

theorem five_starts_iff (x : ℕ) :
    (∀ i, i<5 → Eligible (x+i)) ↔ x=2 ∨ x=3 := by
  constructor
  · intro h
    exact (five_shifts_iff x).mp fun i hi => (h i hi).shift
  · intro e i hi
    exact eligible_small (by omega) (by omega)

theorem six_starts_iff (x : ℕ) :
    (∀ i, i<6 → Eligible (x+i)) ↔ x=2 := by
  constructor
  · intro h
    have a := (five_starts_iff x).mp fun i hi => h i (by omega)
    have b := (five_starts_iff (x+1)).mp (fun i hi => by
      rw [show x+1+i=x+(i+1) by omega]
      exact h (i+1) (by omega))
    omega
  · intro e i hi
    exact eligible_small (by omega) (by omega)

theorem missing_after_three (x : ℕ) (hx : 4≤x) :
    ∃ i, i<5 ∧ ¬Shift (x+i) := by
  classical
  by_contra! h
  have e := (five_shifts_iff x).mp h
  omega

#print axioms no_five_large
#print axioms five_shifts_iff
#print axioms five_starts_iff
#print axioms six_starts_iff
#print axioms missing_after_three

end A154258.Five
