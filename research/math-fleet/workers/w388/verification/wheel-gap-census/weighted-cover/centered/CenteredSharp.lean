import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Sharpness of the centered primorial covering construction

For a radius between y and 2y, fixing the primes at most y to the center covers
the interval using primes at most x precisely when two primes remain above the radius.
-/

namespace WheelCentered

def covered (y L x : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, (∀ p ≤ y, p.Prime → L + 1 ≡ a p [MOD p]) ∧
    ∀ m ∈ Finset.Icc 1 (2*L+1), ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

def primesBetween (a b : ℕ) : Finset ℕ := (Finset.Ioc a b).filter Nat.Prime

theorem mem_between {p a b : ℕ} :
    p ∈ primesBetween a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp [primesBetween, and_assoc]

private def slot (L j : ℕ) := if j = 0 then L else if j = 1 then L + 2 else L + 1 + j

private def slots (y L : ℕ) := insert 0 (insert 1 (primesBetween y L))

private theorem slot_data {y L j : ℕ} (hy : 2 ≤ y) (hL : y ≤ L) (hj : j ∈ slots y L) :
    L ≤ slot L j ∧ slot L j ≤ 2*L+1 ∧ slot L j % 2 = L % 2 ∧
      ∀ p ≤ y, p.Prime → ¬slot L j ≡ L+1 [MOD p] := by
  have not_one {p : ℕ} (hp : p.Prime) : ¬p ∣ 1 := fun h =>
    (by have := Nat.le_of_dvd (by decide : 0 < 1) h; have := hp.two_le; omega)
  simp only [slots, Finset.mem_insert] at hj
  rcases hj with hj | hj | hj
  · subst j
    simp only [slot, if_true]
    refine ⟨by omega, by omega, True.intro, ?_⟩
    intro p _ hp h
    exact not_one hp (by simpa using (Nat.modEq_iff_dvd' (Nat.le_succ L)).mp h)
  · subst j
    simp only [slot, Nat.one_ne_zero, if_false, if_true]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro p _ hp h
    have hd := (Nat.modEq_iff_dvd' (by omega : L+1 ≤ L+2)).mp h.symm
    have diff : L+2-(L+1) = 1 := by omega
    exact not_one hp (diff ▸ hd)
  · obtain ⟨hbig, htop, hjp⟩ := mem_between.mp hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp only [slot, if_neg h0, if_neg h1]
    obtain ⟨k, hk⟩ := hjp.odd_of_ne_two (by omega)
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro p hpy hp h
    have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right (L+1) j)).mp h.symm
    have same : p = j := (Nat.prime_dvd_prime_iff_eq hp hjp).mp (by simpa using hd)
    omega

private theorem slot_injective (L : ℕ) : Function.Injective (slot L) := by
  intro i j eq
  by_cases i0 : i=0 <;> by_cases j0 : j=0 <;> by_cases i1 : i=1 <;> by_cases j1 : j=1 <;>
    simp [slot,i0,j0,i1,j1] at eq <;> omega

private theorem short_equal {a b L q : ℕ} (hq : q.Prime) (q2 : 2 < q)
    (width : L < 2*q - 1) (la : L ≤ a) (lb : L ≤ b) (ua : a ≤ 2*L+1)
    (ub : b ≤ 2*L+1) (parity : a % 2 = b % 2) (cong : a ≡ b [MOD q]) : a = b := by
  have cop : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr fun e =>
    (by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega)
  have step {i j : ℕ} (lo : i ≤ j) (d : j-i < q*2)
      (e : i ≡ j [MOD 2]) (h : i ≡ j [MOD q]) : i = j := by
    have div := cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' lo).mp h)
      ((Nat.modEq_iff_dvd' lo).mp e)
    have := Nat.eq_zero_of_dvd_of_lt div d
    omega
  rcases Nat.le_total a b with h | h
  · exact step h (by omega) parity cong
  · exact (step h (by omega) parity.symm cong.symm).symm

/-- The marked positions need distinct free primes, including both unit-distance positions. -/
theorem two_fresh_necessary {y L x : ℕ} (hy : 2 ≤ y) (yl : y ≤ L) (short : L ≤ 2*y)
    (hcover : covered y L x) :
    ∃ q r : ℕ, L < q ∧ q ≤ x ∧ q.Prime ∧ L < r ∧ r ≤ x ∧ r.Prime ∧ q ≠ r := by
  classical
  obtain ⟨a, centered, cover⟩ := hcover
  have each {j : ℕ} (hj : j ∈ slots y L) :
      ∃ p, p ∈ primesBetween y x ∧ slot L j ≡ a p [MOD p] := by
    obtain ⟨lo, hi, _, no⟩ := slot_data hy yl hj
    obtain ⟨p, px, hp, eq⟩ := cover (slot L j) (Finset.mem_Icc.mpr ⟨by omega, hi⟩)
    have large : y < p := by
      by_contra! small
      exact no p small hp (eq.trans (centered p small hp).symm)
    exact ⟨p, mem_between.mpr ⟨large,px,hp⟩, eq⟩
  let f (j : ℕ) := if h : j ∈ slots y L then (each h).choose else 0
  have f_spec {j : ℕ} (hj : j ∈ slots y L) :
      f j ∈ primesBetween y x ∧ slot L j ≡ a (f j) [MOD f j] := by
    simpa only [f, dif_pos hj] using (each hj).choose_spec
  have count := Finset.card_le_card_of_injOn (s := slots y L) (t := primesBetween y x) f
    (fun i hi => (f_spec hi).1) (by
      intro i hi j hj same
      obtain ⟨yi,_,hp⟩ := mem_between.mp (f_spec hi).1
      obtain ⟨li,ui,ei,_⟩ := slot_data hy yl hi
      obtain ⟨lj,uj,ej,_⟩ := slot_data hy yl hj
      have ce := (f_spec hj).2
      rw [← same] at ce
      exact slot_injective L (short_equal hp (by omega) (by omega) li lj ui uj
        (ei.trans ej.symm) ((f_spec hi).2.trans ce.symm)))
  have n0 : 0 ∉ insert 1 (primesBetween y L) := by simp [primesBetween]
  have n1 : 1 ∉ primesBetween y L := by
    intro h
    have := (mem_between.mp h).1
    omega
  rw [slots, Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n1] at count
  have subset : primesBetween y x ⊆ primesBetween y L ∪ primesBetween L x := by
    intro p hp
    obtain ⟨py,px,prime⟩ := mem_between.mp hp
    by_cases top : p ≤ L
    · exact Finset.mem_union_left _ (mem_between.mpr ⟨py,top,prime⟩)
    · exact Finset.mem_union_right _ (mem_between.mpr ⟨by omega,px,prime⟩)
  have h₁ := Finset.card_le_card subset
  have h₂ := Finset.card_union_le (primesBetween y L) (primesBetween L x)
  obtain ⟨q,hq,r,hr,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (primesBetween L x).card)
  obtain ⟨lq,qx,pq⟩ := mem_between.mp hq
  obtain ⟨lr,rx,pr⟩ := mem_between.mp hr
  exact ⟨q,r,lq,qx,pq,lr,rx,pr,ne⟩

/-- Center all primes through L, using two fresh primes for the two offsets ±1. -/
theorem two_fresh_sufficient {y L x q r : ℕ} (hy : 2 ≤ y) (yl : y ≤ L)
    (lq : L < q) (qx : q ≤ x) (hq : q.Prime) (lr : L < r) (rx : r ≤ x)
    (hr : r.Prime) (ne : q ≠ r) : covered y L x := by
  let c := L+1
  let a (p : ℕ) := if p=q then L else if p=r then L+2 else c
  have old {p : ℕ} (hp : p ≤ L) : a p = c := by
    have nq : p ≠ q := by omega
    have nr : p ≠ r := by omega
    simp [a,nq,nr]
  refine ⟨a, fun p hp _ => ?_, ?_⟩
  · simpa only [old (hp.trans yl)] using (Nat.ModEq.rfl : L+1 ≡ c [MOD p])
  intro m hm
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
  by_cases left : m=L
  · subst m
    exact ⟨q,qx,hq,by simp [a,Nat.ModEq]⟩
  by_cases right : m=L+2
  · subst m
    exact ⟨r,rx,hr,by simp [a,Ne.symm ne,Nat.ModEq]⟩
  by_cases mid : m=c
  · exact ⟨2,by omega,Nat.prime_two,by simpa only [mid,old (by omega : 2 ≤ L)] using (Nat.ModEq.rfl : c ≡ c [MOD 2])⟩
  by_cases low : m<c
  · have dist : 2 ≤ c-m := by dsimp [c] at *; omega
    obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd (by omega : c-m ≠ 1)
    have py := Nat.le_of_dvd (by omega : 0 < c-m) div
    have pl : p ≤ L := by dsimp [c] at *; omega
    exact ⟨p,by omega,prime,by rw [old pl]; exact (Nat.modEq_iff_dvd' low.le).mpr div⟩
  · have dist : 2 ≤ m-c := by dsimp [c] at *; omega
    obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd (by omega : m-c ≠ 1)
    have py := Nat.le_of_dvd (by omega : 0 < m-c) div
    have pl : p ≤ L := by dsimp [c] at *; omega
    exact ⟨p,by omega,prime,by rw [old pl]; exact ((Nat.modEq_iff_dvd' (by omega : c ≤ m)).mpr div).symm⟩

theorem centered_iff_two_fresh {y L x : ℕ} (hy : 2 ≤ y) (yl : y ≤ L) (short : L ≤ 2*y) :
    covered y L x ↔ ∃ q r : ℕ, L < q ∧ q ≤ x ∧ q.Prime ∧ L < r ∧ r ≤ x ∧ r.Prime ∧ q ≠ r := by
  refine ⟨two_fresh_necessary hy yl short, ?_⟩
  rintro ⟨q,r,lq,qx,hq,lr,rx,hr,ne⟩
  exact two_fresh_sufficient hy yl lq qx hq lr rx hr ne

#print axioms two_fresh_necessary
#print axioms two_fresh_sufficient
#print axioms centered_iff_two_fresh

end WheelCentered
