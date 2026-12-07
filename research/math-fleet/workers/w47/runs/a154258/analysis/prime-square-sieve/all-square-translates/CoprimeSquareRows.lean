import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace SunA154258.CoprimeSquareRows

def sizesCheck (cut : ℕ) (offsets : List ℕ) : Bool :=
  offsets.all (fun a => decide (a+1 < (cut+1)*(cut+1)))

def separatedCheck (cut : ℕ) (offsets : List ℕ) : Bool :=
  offsets.all (fun a => offsets.all (fun b => (List.range (b-a+1)).all (fun q =>
    if a<b ∧ q∣b-a ∧ q.Prime then
      (List.range q).all (fun r => decide (0<r ∨ cut<q → (r*r)%q≠a%q))
    else true)))

theorem no_common_prime {cut m a b q : ℕ} {offsets : List ℕ}
    (checked : separatedCheck cut offsets=true) (sizes : sizesCheck cut offsets=true)
    (pm : m.Prime) (large : cut<m) (am : a∈offsets) (bm : b∈offsets) (ab : a<b)
    (pq : q.Prime) (left : q∣m*m-a) (right : q∣m*m-b) : False := by
  have cap := of_decide_eq_true (List.all_eq_true.mp sizes b bm)
  have ml : (cut+1)*(cut+1)≤m*m := Nat.mul_le_mul (by omega) (by omega)
  have diff : m*m-a-(m*m-b)=b-a := by omega
  have factor := Nat.dvd_sub left right
  rw [diff] at factor
  have up := Nat.le_of_dvd (show 0<b-a by omega) factor
  have pos : 0<m%q ∨ cut<q := by
    by_cases h : 0<m%q
    · exact Or.inl h
    · have dv := Nat.dvd_of_mod_eq_zero (show m%q=0 by omega)
      rcases pm.eq_one_or_self_of_dvd q dv with one | same
      · exact False.elim (pq.ne_one one)
      · exact Or.inr (same.symm ▸ large)
  have t1 := List.all_eq_true.mp checked a am
  have t2 := List.all_eq_true.mp t1 b bm
  have t3 := List.all_eq_true.mp t2 q (List.mem_range.mpr (by omega))
  rw [if_pos ⟨ab,factor,pq⟩] at t3
  have t4 := List.all_eq_true.mp t3 (m%q) (List.mem_range.mpr (Nat.mod_lt _ pq.pos))
  have no := (of_decide_eq_true t4) pos
  obtain ⟨v,ev⟩ := left
  have eq : m*m=a+q*v := by omega
  apply no
  rw [← Nat.mul_mod, eq]
  simp


/-- Distinct rows of a verified table give coprime residuals for all prime roots above cut. -/
theorem coprime {cut m a b : ℕ} {offsets : List ℕ} (checked : separatedCheck cut offsets=true)
    (sizes : sizesCheck cut offsets=true) (pm : m.Prime) (large : cut<m)
    (am : a∈offsets) (bm : b∈offsets) (ne : a≠b) : (m*m-a).Coprime (m*m-b) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d da db
  by_contra hn
  obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd hn
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact no_common_prime checked sizes pm large am bm lt pq (qd.trans da) (qd.trans db)
  · exact no_common_prime checked sizes pm large bm am gt pq (qd.trans db) (qd.trans da)


theorem distinct_least_factors {cut m a b : ℕ} {offsets : List ℕ}
    (checked : separatedCheck cut offsets=true) (sizes : sizesCheck cut offsets=true)
    (pm : m.Prime) (large : cut<m) (am : a∈offsets) (bm : b∈offsets) (ne : a≠b) :
    (m*m-a).minFac ≠ (m*m-b).minFac := by
  have cap := of_decide_eq_true (List.all_eq_true.mp sizes a am)
  have sq : (cut+1)*(cut+1)≤m*m := Nat.mul_le_mul (by omega) (by omega)
  have pr := Nat.minFac_prime (show m*m-a≠1 by omega)
  intro same
  have r : (m*m-a).minFac ∣ m*m-b := by rw [same]; exact Nat.minFac_dvd _
  exact pr.ne_one (Nat.gcd_eq_one_iff.mp (coprime checked sizes pm large am bm ne) _
    (Nat.minFac_dvd _) r)

structure Item where
  d : ℕ
  i : ℕ
  j : ℕ

def indexCheck (h : ℕ) (rows : List Item) : Bool :=
  rows.all (fun v => decide (1<v.i ∧ 1<v.j ∧ (Nat.fastFib v.i%2=1 ∨ Nat.fastFib v.j%2=1) ∧
    v.d+h=Nat.fastFib v.i+(Nat.fastFib v.j)^2 ∧ v.d%2=0))

private theorem indices {h a : ℕ} {rows : List Item} (verified : indexCheck h rows=true)
    (mem : a∈rows.map Item.d) :
    ∃ i j : ℕ, 1<i ∧ 1<j ∧ (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧
      a+h = Nat.fib i+(Nat.fib j)^2 ∧ a%2=0 := by
  rw [List.mem_map] at mem
  obtain ⟨t,ht,rfl⟩ := mem
  have facts := List.all_eq_true.mp verified t ht
  simp only [decide_eq_true_eq,Nat.fastFib_eq] at facts
  exact ⟨t.i,t.j,facts.1,facts.2.1,facts.2.2.1.imp Nat.odd_iff.mpr Nat.odd_iff.mpr,
    facts.2.2.2⟩

/-- Link the checked indices to a concrete candidate prime summand. -/
theorem admissible_residual {cut h m a : ℕ} {rows : List Item} (verified : indexCheck h rows=true)
    (sizes : sizesCheck cut (rows.map Item.d)=true) (pm : m.Prime) (large : cut<m)
    (odd_root : m≠2) (am : a∈rows.map Item.d) :
    1<m*m-a ∧ Odd (m*m-a) ∧ ∃ i j : ℕ, 1<i ∧ 1<j ∧
      (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ (m*m-a)+Nat.fib i+(Nat.fib j)^2=m*m+h := by
  obtain ⟨i,j,hi,hj,par,sum,even⟩ := indices verified am
  have cap := of_decide_eq_true (List.all_eq_true.mp sizes a am)
  have sq : (cut+1)*(cut+1)≤m*m := Nat.mul_le_mul (by omega) (by omega)
  have odd : m%2=1 := Nat.odd_iff.mp (pm.odd_of_ne_two odd_root)
  have sqodd : (m*m)%2=1 := by rw [Nat.mul_mod,odd]; decide
  exact ⟨by omega,Nat.odd_iff.mpr (by omega),i,j,hi,hj,par,by omega⟩



#print axioms coprime
#print axioms admissible_residual
end SunA154258.CoprimeSquareRows
