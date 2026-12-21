import SierpinskiAcceptedFinite108

namespace SierpinskiFiniteConsequences

abbrev Good (n : Nat) := SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n

def CoversThrough (B : Nat) : Prop := ∀ m, 2 ≤ m → m ≤ B → Good m

theorem multiples {B m n : Nat} (window : CoversThrough B) (pos : 0 < n)
    (nonunit : 2 ≤ m) (small : m ≤ B) (factor : m ∣ n) : Good n :=
  FiveTrial.of_divisor pos factor (window m nonunit small)

private theorem lower_product (B : Nat) (xs : List Nat) (bound : ∀ m ∈ xs, B ≤ m) :
    B^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := bound a (by simp)
    have tail := ih (fun m hm => bound m (List.mem_cons_of_mem _ hm))
    simpa only [List.length_cons,List.prod_cons,pow_succ,Nat.mul_comm (B^xs.length) B] using
      Nat.mul_le_mul head tail

private theorem member_dvd {m : Nat} {xs : List Nat} (has : m ∈ xs) : m ∣ xs.prod := by
  induction xs with
  | nil => simp at has
  | cons a xs ih =>
    rcases List.mem_cons.mp has with eqn | rest
    · subst a
      exact ⟨xs.prod,rfl⟩
    · obtain ⟨q,hq⟩ := ih rest
      exact ⟨a*q,by simp only [List.prod_cons,hq]; ac_rfl⟩

theorem bounded_factor {B : Nat} (positive : 0 < B) (xs : List Nat) (nonempty : xs ≠ [])
    (cap : xs.prod ≤ B^xs.length) : ∃ m ∈ xs, m ≤ B := by
  cases xs with
  | nil => exact False.elim (nonempty rfl)
  | cons a rest =>
    by_contra missing
    have larger (m : Nat) (mem : m ∈ a::rest) : B < m := by
      by_contra! small
      exact missing ⟨m,mem,small⟩
    have tail := lower_product B rest (fun m hm =>
      Nat.le_of_lt (larger m (List.mem_cons_of_mem _ hm)))
    have strict : B^(a::rest).length < (a::rest).prod := by
      calc
        B^(a::rest).length = B*B^rest.length := by simp [pow_succ,Nat.mul_comm]
        _ < a*B^rest.length := Nat.mul_lt_mul_of_pos_right (larger a (by simp)) (pow_pos positive _)
        _ ≤ a*rest.prod := Nat.mul_le_mul_left _ tail
        _ = (a::rest).prod := rfl
    exact (Nat.not_lt_of_ge cap) strict

/-- Every positive integer with at least this many nonunit factors has a decomposition
whenever its size is bounded by the matching power of the verified window. -/
theorem from_factor_count {B n : Nat} (window : CoversThrough B) (Bpos : 0 < B)
    (pos : 0 < n) (xs : List Nat) (nonempty : xs ≠ []) (nonunits : ∀ m ∈ xs, 2 ≤ m)
    (divides : xs.prod ∣ n) (cap : n ≤ B^xs.length) : Good n := by
  obtain ⟨m,mem,small⟩ := bounded_factor Bpos xs nonempty ((Nat.le_of_dvd pos divides).trans cap)
  exact multiples window pos (nonunits m mem) small (dvd_trans (member_dvd mem) divides)

/-- A verified interval through B settles every composite through its square. -/
theorem composites_through_square {B n : Nat} (window : CoversThrough B) (Bpos : 0 < B)
    (low : 2 ≤ n) (high : n ≤ B^2) (composite : ¬n.Prime) : Good n := by
  obtain ⟨p,prime,⟨q,split⟩⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have qpos : 2 ≤ q := by
    by_contra! small
    have boundary : q=0 ∨ q=1 := by omega
    rcases boundary with zero | one
    · simp [zero] at split
      omega
    · have np : n=p := by simpa only [one,Nat.mul_one] using split
      exact composite (np.symm ▸ prime)
  apply from_factor_count window Bpos (by omega) [p,q] (by simp)
  · intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact prime.two_le
    · exact qpos
  · have eqprod : ([p,q] : List Nat).prod=n := by simp [split]
    simpa only [eqprod] using (dvd_refl n)
  · simpa using high

theorem window17 : CoversThrough (10^17) :=
  fun _ low high => SierpinskiFusedResult.all_egyptian_through_seventeen low high

theorem composites_through_34 {n : Nat} (low : 2 ≤ n) (high : n ≤ 10^34)
    (composite : ¬n.Prime) : Good n := by
  exact composites_through_square window17 (by decide) low
    (high.trans (by decide : 10^34 ≤ (10^17)^2)) composite

theorem counterexample_through_34_is_prime {n : Nat} (low : 2 ≤ n) (high : n ≤ 10^34)
    (failure : ¬Good n) : n.Prime := by
  by_contra composite
  exact failure (composites_through_34 low high composite)

theorem prime_factors_of_counterexample {n p : Nat} (pos : 0 < n) (prime : p.Prime)
    (divides : p ∣ n) (failure : ¬Good n) : 10^17 < p := by
  by_contra! small
  exact failure (multiples window17 pos prime.two_le small divides)

def Weighted108 (n : Nat) : Prop :=
  ∃ x a b : Nat, n < 5*x ∧ 3*x ≤ n ∧ 108*(5*x-n) ≤ n ∧
    a ∣ x ∧ b ∣ x ∧ (5*x-n) ∣ a+b

theorem weighted_multiples {n k : Nat} (positive : 0 < k) (good : Weighted108 n) :
    Weighted108 (k*n) := by
  obtain ⟨x,a,b,lower,upper,tight,⟨u,hu⟩,⟨v,hv⟩,⟨z,hz⟩⟩ := good
  have scaled : 5*(k*x)-k*n = k*(5*x-n) := by
    rw [show 5*(k*x)=k*(5*x) by ring,Nat.mul_sub]
  refine ⟨k*x,k*a,k*b,?_,?_,?_,⟨u,?_⟩,⟨v,?_⟩,⟨z,?_⟩⟩
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left lower positive
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_left k upper
  · rw [scaled]
    calc
      108*(k*(5*x-n)) = k*(108*(5*x-n)) := by ring
      _ ≤ k*n := Nat.mul_le_mul_left k tight
  · rw [hu]; ring
  · rw [hv]; ring
  · rw [scaled]
    calc
      k*a+k*b = k*(a+b) := by ring
      _ = (k*(5*x-n))*z := by rw [hz]; ring

theorem all_masked_multiples {p k : Nat} (nonunit : p≠1) (cap : p≤10^17)
    (base : p%278460=1) (masks : SierpinskiFusedResult.fullMask p=true) (pos : 0 < k) :
    Weighted108 (k*p) :=
  weighted_multiples pos (SierpinskiFusedResult.strong_first_divisor nonunit cap base masks)

def period : Nat := 278460*(SierpinskiFusedResult.original.map Prod.fst).prod

private theorem screen_periods : SierpinskiFusedResult.original.all
    (fun t => decide (t.1 ∣ period))=true := by decide +kernel

private theorem transfer_masks {a b : Nat} (modular : Nat.ModEq period a b)
    (pass : SierpinskiFusedResult.fullMask b=true) : SierpinskiFusedResult.fullMask a=true := by
  apply List.all_eq_true.mpr
  intro t ht
  have divides := of_decide_eq_true (List.all_eq_true.mp screen_periods t ht)
  have equal : a%t.1=b%t.1 := modular.of_dvd divides
  change t.2.testBit (a%t.1)=true
  rw [equal]
  exact List.all_eq_true.mp pass t ht

def progression (t : Nat) : Nat := (1+period*t)*1054171591201

theorem progression_hits (t : Nat) : (progression t)%278460=1 ∧
    SierpinskiFusedResult.fullMask (progression t)=true ∧ Weighted108 (progression t) := by
  have factor : period ∣ period*t := ⟨t,rfl⟩
  have scale : Nat.ModEq period (1+period*t) 1 := by simp [Nat.ModEq, Nat.add_mod]
  have modular : Nat.ModEq period (progression t) 1054171591201 := by
    simpa only [progression,Nat.one_mul] using scale.mul_right 1054171591201
  have root : SierpinskiFusedResult.fullMask 1054171591201=true := by decide +kernel
  have base : 1054171591201%278460=1 := by decide +kernel
  have step : 278460 ∣ period := ⟨_,rfl⟩
  refine ⟨?_,transfer_masks modular root,?_⟩
  · exact (modular.of_dvd step).trans (show Nat.ModEq 278460 1054171591201 1 from base)
  · exact all_masked_multiples (by decide) (by decide) base root (by omega)

theorem arbitrarily_large_masked_hits (L : Nat) :
    ∃ n, L < n ∧ 10^17 < n ∧ n%278460=1 ∧ SierpinskiFusedResult.fullMask n=true ∧ Weighted108 n := by
  let t := L+10^17+1
  have pos : 1≤period := by decide +kernel
  have first : t≤period*t := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right t pos
  have big : 1+period*t≤progression t := by
    simpa only [Nat.mul_one,progression] using
      Nat.mul_le_mul_left (1+period*t) (show 1≤1054171591201 by decide)
  obtain ⟨base,pass,good⟩ := progression_hits t
  have gtL : L < progression t := by
    have : t ≤ progression t := first.trans ((Nat.le_add_left _ 1).trans big)
    dsimp [t] at this
    omega
  have gt17 : 10^17 < progression t := by
    have : t ≤ progression t := first.trans ((Nat.le_add_left _ 1).trans big)
    dsimp [t] at this
    omega
  exact ⟨progression t,gtL,gt17,base,pass,good⟩

#print axioms weighted_multiples
#print axioms arbitrarily_large_masked_hits

#print axioms from_factor_count
#print axioms composites_through_square
#print axioms composites_through_34
#print axioms counterexample_through_34_is_prime
#print axioms prime_factors_of_counterexample

end SierpinskiFiniteConsequences
