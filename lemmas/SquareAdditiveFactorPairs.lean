import Init

namespace SquareAdditiveSearch

/-- The positive factor pairs of N with equal parity, ordered by their smaller factor. -/
def factorPairs (N : Nat) : List (Nat × Nat) :=
  ((List.range (N.sqrt + 1)).filter (fun r =>
    decide (0 < r ∧ r ≤ N / r ∧ r * (N / r) = N ∧ r % 2 = (N / r) % 2))).map
      (fun r => (r, N / r))

theorem mem_factorPairs {N r s : Nat} :
    (r,s) ∈ factorPairs N ↔ 0 < r ∧ r ≤ s ∧ r*s = N ∧ r%2 = s%2 := by
  constructor
  · intro h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    cases e
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  · rintro ⟨hr,hrs,prod,par⟩
    have div : N / r = s := Nat.div_eq_of_eq_mul_right hr prod.symm
    have bound : r ≤ N.sqrt := by
      apply Decidable.byContradiction
      intro h
      have x := Nat.mul_self_le_mul_self (show N.sqrt.succ ≤ r by omega)
      have y := Nat.mul_le_mul_left r hrs
      have z := Nat.lt_succ_sqrt N
      omega
    apply List.mem_map.mpr
    refine ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩, by simp [div]⟩
    exact decide_eq_true (by simpa [div] using And.intro hr ⟨hrs,prod,par⟩)

private theorem difference_id (v t : Nat) :
    (v+t)^2 = v^2 + t*((v+t)+v) := by
  simp [Nat.pow_two, Nat.mul_add, Nat.mul_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The factor-pair bijection includes the zero smaller root, where r=s. -/
theorem twoSquares {N u v : Nat} (positive : 0 < N) :
    u^2 = v^2 + N ↔ ∃ rs ∈ factorPairs N,
      u = (rs.2 + rs.1)/2 ∧ v = (rs.2 - rs.1)/2 := by
  constructor
  · intro h
    have le : v ≤ u := by
      apply Decidable.byContradiction
      intro contra
      have := Nat.mul_self_lt_mul_self (show u<v by omega)
      simp only [Nat.pow_two] at h
      omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    have prod : t*((v+t)+v)=N := by have := difference_id v t; omega
    have ht : 0<t := by
      by_cases zero : t=0
      · simp [zero] at prod
        omega
      · omega
    exact ⟨(t,(v+t)+v),mem_factorPairs.mpr ⟨ht, by omega, prod, by omega⟩,by dsimp; omega,by dsimp; omega⟩
  · rintro ⟨⟨r,s⟩,pair,hu,hv⟩
    dsimp at hu hv
    obtain ⟨_,hrs,prod,par⟩ := mem_factorPairs.mp pair
    have x : u = v+r := by omega
    have y : (v+r)+v=s := by omega
    rw [x,difference_id,y,prod]

/-- All natural solutions with a common cleared denominator are enumerated exactly. -/
theorem denominatorTwoSquares {D q u v : Nat} (hD : 0<D) (hq : 0<q) :
    u^2 = v^2 + D*q^2 ↔ ∃ rs ∈ factorPairs (D*q^2),
      u=(rs.2+rs.1)/2 ∧ v=(rs.2-rs.1)/2 :=
  twoSquares (Nat.mul_pos hD (Nat.pow_pos hq))

/-- Exact signed-integer square test; the witness is its nonnegative square root. -/
def squareTest (z : Int) : Bool :=
  decide (0 ≤ z ∧ z.toNat.sqrt ^ 2 = z.toNat)

theorem squareTest_iff (z : Int) : squareTest z = true ↔ ∃ v : Nat, z=(v^2 : Nat) := by
  unfold squareTest
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hs⟩
    exact ⟨z.toNat.sqrt, by rw [hs,Int.toNat_of_nonneg hn]⟩
  · rintro ⟨v,rfl⟩
    simp only [Int.natCast_nonneg, Int.toNat_natCast, true_and]
    have bound := Nat.sqrt_le (v^2)
    have strict := Nat.lt_succ_sqrt (v^2)
    have eq : (v^2).sqrt = v := by
      apply Decidable.byContradiction
      intro h
      rcases Nat.lt_or_gt_of_ne h with lo | hi
      · have h' := Nat.mul_self_le_mul_self (show (v^2).sqrt.succ ≤ v by omega)
        simp only [Nat.pow_two] at strict h'
        omega
      · have h' := Nat.mul_self_lt_mul_self hi
        simp only [Nat.pow_two] at bound h'
        omega
    rw [eq]

/-- Candidate signed new row numerators for columns based at b, including b+D.
The integer z represents the rational row shift z/q². -/
def rowCandidates (b : Int) (D q : Nat) (other : List Int) : List Int :=
  let scale := (q^2 : Nat)
  let shifts := (factorPairs (D*scale)).map (fun rs =>
    ((((rs.2-rs.1)/2)^2 : Nat) - b*(scale : Int)))
  shifts.filter (fun z => other.all (fun c => squareTest (z+c*(scale : Int))))

theorem mem_rowCandidates {b z : Int} {D q : Nat} (hD : 0<D) (hq : 0<q)
    (other : List Int) :
    z ∈ rowCandidates b D q other ↔
      ∀ c ∈ (b :: (b+(D:Int)) :: other), ∃ w : Nat, z+c*(q^2 : Nat) = (w^2 : Nat) := by
  have hi : (b + (D:Int)) * (q^2 : Nat) = b * (q^2 : Nat) + (D*q^2 : Nat) := by
    rw [Int.add_mul, Int.natCast_mul]
  constructor
  · intro found
    obtain ⟨mem, rest⟩ := List.mem_filter.mp found
    obtain ⟨rs, hrs, hz⟩ := List.mem_map.mp mem
    let u := (rs.2+rs.1)/2
    let v := (rs.2-rs.1)/2
    have eqn : u^2 = v^2+D*q^2 := (denominatorTwoSquares hD hq).mpr ⟨rs,hrs,rfl,rfl⟩
    have first : z+b*(q^2 : Nat) = (v^2 : Nat) := by change (v^2 : Nat) - b*(q^2 : Nat) = z at hz; omega
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · exact h ▸ ⟨v,first⟩
    · rcases List.mem_cons.mp h with h | h
      · subst c
        refine ⟨u,?_⟩
        rw [hi,eqn,Int.natCast_add]
        omega
      · exact (squareTest_iff _).mp ((List.all_eq_true.mp rest) c h)
  · intro all
    obtain ⟨v,hv⟩ := all b (by simp)
    obtain ⟨u,hu⟩ := all (b+(D:Int)) (by simp)
    rw [hi] at hu
    have eqn : u^2 = v^2+D*q^2 := by omega
    obtain ⟨rs,hrs,_,vval⟩ := (denominatorTwoSquares hD hq).mp eqn
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_map.mpr
      refine ⟨rs,hrs,?_⟩
      rw [← vval]
      omega
    · apply List.all_eq_true.mpr
      intro c hc
      exact (squareTest_iff _).mpr (all c (by simp [hc]))

/-- In the original difference-of-squares equation the unique smaller factor is
the difference of the roots and the larger factor is their sum. -/
theorem canonicalFactors {N u v : Nat} (hN : 0<N) :
    u^2-v^2=N ↔ (u-v,u+v) ∈ factorPairs N := by
  constructor
  · intro diff
    have eq : u^2 = v^2 + N := by omega
    obtain ⟨⟨r,s⟩, pair, a,b⟩ := (twoSquares hN).mp eq
    obtain ⟨_,hrs,_,par⟩ := mem_factorPairs.mp pair
    dsimp at a b
    have small : u-v=r := by omega
    have large : u+v=s := by omega
    simpa [small,large] using pair
  · intro pair
    obtain ⟨hr,_,prod,_⟩ := mem_factorPairs.mp pair
    have hle : v≤u := by omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [Nat.add_sub_cancel_left] at prod
    rw [difference_id,prod]
    omega

/-- An odd prime power dividing the difference of two squares occupies a
single signed factor if the prime is coprime to the smaller root. -/
theorem primePowerSigned {p k u v : Nat}
    (prime : 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p)
    (odd : p%2=1) (unit : p.Coprime u) (le : u≤v)
    (h : p^(2*k) ∣ (v-u)*(v+u)) :
    p^(2*k) ∣ v-u ∨ p^(2*k) ∣ v+u := by
  have cop (a : Nat) (nd : ¬p∣a) : p.Coprime a := by
    rcases prime.2 (p.gcd a) (Nat.gcd_dvd_left _ _) with one | equal
    · exact one
    · have div := Nat.gcd_dvd_right p a
      rw [equal] at div
      exact False.elim (nd div)
  by_cases first : p∣v-u
  · have last : ¬p∣v+u := by
      intro both
      have twice := Nat.dvd_sub both first
      rw [show v+u-(v-u)=2*u by omega] at twice
      have bound := Nat.le_of_dvd (by decide : 0<2) (unit.dvd_of_dvd_mul_right twice)
      have gt := prime.1
      omega
    exact Or.inl (((cop _ last).pow_left (2*k)).dvd_of_dvd_mul_right h)
  · exact Or.inr (((cop _ first).pow_left (2*k)).dvd_of_dvd_mul_left h)

#print axioms canonicalFactors
#print axioms primePowerSigned
#print axioms denominatorTwoSquares
#print axioms mem_rowCandidates

end SquareAdditiveSearch
