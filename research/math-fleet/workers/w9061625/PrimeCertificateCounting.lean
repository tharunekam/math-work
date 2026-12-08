import PrimeCertificateQuadratic

namespace PartitionPrimeCertificate

/-- This elementary definition agrees with Nat.prime_def in Mathlib. -/
def ByDivisors (q : Nat) : Prop := 1 < q ∧ ∀ r, r ∣ q → r = 1 ∨ r = q

private theorem existsDivisor (n : Nat) (large : 1 < n) : ∃ p, ByDivisors p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ByDivisors n
    · exact ⟨n,hp,Nat.dvd_refl _⟩
    · have proper : ∃ r, r ∣ n ∧ r ≠ 1 ∧ r ≠ n := by
        apply Classical.byContradiction
        intro none
        apply hp
        refine ⟨large,fun r hr => ?_⟩
        by_cases h : r = 1
        · exact Or.inl h
        · exact Or.inr (Classical.byContradiction fun different => none ⟨r,hr,h,different⟩)
      obtain ⟨r,hr,notOne,notN⟩ := proper
      have le := Nat.le_of_dvd (by omega : 0 < n) hr
      have pos : 0 < r := by
        by_cases zero : r=0
        · simp [zero] at hr
          omega
        · omega
      obtain ⟨p,pp,pd⟩ := ih r (by omega) (by omega)
      exact ⟨p,pp,Nat.dvd_trans pd hr⟩

private theorem leastPositive {R : Nat → Prop} {n : Nat} (pos : 0 < n) (ret : R n) :
    ∃ r, 0 < r ∧ R r ∧ ∀ t, 0 < t → R t → r ≤ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ t, 0 < t ∧ t < n ∧ R t
    · obtain ⟨t,ht,lt,ok⟩ := smaller
      exact ih t lt ht ok
    · exact ⟨n,pos,ret,fun t ht ok => by
        by_cases le : n ≤ t
        · exact le
        · exact False.elim (smaller ⟨t,ht,by omega,ok⟩)⟩

/-- If every one-prime-factor quotient of a period fails, all positive returns
up to that period are exactly the period. The function need only admit the
stated subtraction and repeated-return identities. -/
theorem firstReturnExact {α : Type} {val : Nat → α} {L : Nat} (pos : 0 < L)
    (ret : val L = val 0)
    (sub : ∀ i j, i ≤ j → j ≤ L → val i = val j → val (j-i) = val 0)
    (multipleReturn : ∀ e, val e = val 0 → ∀ k, val (e*k) = val 0)
    (proper : ∀ q, ByDivisors q → q ∣ L → val (L/q) ≠ val 0) :
    ∀ t, 0 < t → val t = val 0 → L ≤ t := by
  obtain ⟨r,hr,hit,minimum⟩ := leastPositive (R := fun t => val t = val 0) pos ret
  have rle := minimum L pos ret
  have mult : r ∣ L := by
    have eq : L%r = 0 := by
      by_cases z : L%r = 0
      · exact z
      · have decomposition := Nat.div_add_mod L r
        have repeated := multipleReturn r hit (L/r)
        have rest := sub (r*(L/r)) L (by omega) (Nat.le_refl _) (repeated.trans ret.symm)
        have remainder : L-r*(L/r)=L%r := by omega
        rw [remainder] at rest
        have := minimum (L%r) (by omega) rest
        have := Nat.mod_lt L hr
        omega
    exact Nat.dvd_of_mod_eq_zero eq
  obtain ⟨z,hz⟩ := mult
  have eq : r = L := by
    by_cases same : r = L
    · exact same
    · have zbig : 1 < z := by
        by_cases z0 : z=0
        · simp [z0] at hz
          omega
        · by_cases z1 : z=1
          · simp [z1] at hz
            omega
          · omega
      obtain ⟨q,hq,j,hj⟩ := existsDivisor z zbig
      have form : L = q*(r*j) := by rw [hz,hj]; ac_rfl
      have divisor : q ∣ L := ⟨r*j,form⟩
      have index : L/q = r*j := by
        rw [form,Nat.mul_div_cancel_left _ (by have := hq.1; omega)]
      exact False.elim (proper q hq divisor (index ▸ multipleReturn r hit j))
  exact eq ▸ minimum

/-- Injective powers with indices 0,...,L-1 give the elementary finite
cardinality bound for any explicit list containing all their values. -/
theorem distinctReturnCount {α : Type} {L : Nat} {v : Nat → α} (box : List α)
    (inside : ∀ i, i < L → v i ∈ box)
    (sub : ∀ i j, i ≤ j → j ≤ L → v i = v j → v (j-i) = v 0)
    (minimum : ∀ t, 0 < t → v t = v 0 → L ≤ t) : L ≤ box.length := by
  let xs := (List.range L).map v
  have inj {i j : Nat} (hi : i < L) (hj : j < L) (eq : v i = v j) : i=j := by
    by_cases le : i ≤ j
    · by_cases same : i=j
      · exact same
      · have := minimum (j-i) (by omega) (sub i j le (by omega) eq)
        omega
    · have := minimum (i-j) (by omega) (sub j i (by omega) (by omega) eq.symm)
      omega
  have nd : xs.Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp_of_mem fun hi hj ne eq =>
      ne (inj (List.mem_range.mp hi) (List.mem_range.mp hj) eq))
  have all : xs ⊆ box := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact inside i (List.mem_range.mp hi)
  have := nd.length_le_of_subset all
  simpa [xs] using this

end PartitionPrimeCertificate
