import ActualPrimeBands

namespace Fleet687.Rosser.HornerBound

noncomputable def highPrimes (b x : ℕ) : List ℕ :=
  (highBands (primeList b x)).flatMap ChargedBand.primes

private theorem fold_rows (b x : ℕ) (js : List ℕ) (acc : List (ChargedBand ℕ)) :
    (js.foldl (fun bs j => numericBand 1229 j (primeList b x j) :: bs) acc).flatMap ChargedBand.primes =
      js.reverse.flatMap (primeList b x) ++ acc.flatMap ChargedBand.primes := by
  induction js generalizing acc with
  | nil => rfl
  | cons j js ih =>
    simp [ih,List.append_assoc,numericBand]

private theorem high_rows (b x : ℕ) :
    highPrimes b x = indices.reverse.flatMap (primeList b x) := by
  simpa [highPrimes,highBands] using fold_rows b x indices []

private theorem index_interval (j : ℕ) : j∈indices ↔ 3≤j ∧ j<512 := by
  change j∈(List.range 509).map _ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨i,member,rfl⟩
    have bound := List.mem_range.mp member
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨j-3,List.mem_range.mpr (by omega),by omega⟩

private theorem row_contains {b p : ℕ} (n : ℕ) (start : 2^(3*b)<p)
    (finish : p≤2^((3+n)*b)) :
    ∃ j, 3≤j ∧ j<3+n ∧ 2^(j*b)<p ∧ p≤2^((j+1)*b) := by
  induction n with
  | zero => exfalso; exact (Nat.not_lt_of_ge finish) start
  | succ n ih =>
    by_cases before : p≤2^((3+n)*b)
    · obtain ⟨j,lo,hi,left,right⟩ := ih before
      exact ⟨j,lo,by omega,left,right⟩
    · exact ⟨3+n,by omega,by omega,Nat.lt_of_not_ge before,finish⟩

/-- The row labels give exactly the truncated high-prime interval, including
the closed upper endpoint of every individual band. -/
theorem mem_highPrimes (b x p : ℕ) : p∈highPrimes b x ↔
    p.Prime ∧ 2^(3*b)<p ∧ p≤x ∧ p≤2^(512*b) := by
  rw [high_rows,List.mem_flatMap]
  constructor
  · rintro ⟨j,member,live⟩
    obtain ⟨jlo,jhi⟩ := (index_interval j).mp (List.mem_reverse.mp member)
    obtain ⟨between,prime⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp live)
    obtain ⟨lower,upper⟩ := Finset.mem_Ioc.mp between
    have start := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right b jlo)
    have endpt := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right b jhi)
    exact ⟨prime,start.trans_lt lower,upper.trans (min_le_left _ _),(upper.trans (min_le_right _ _)).trans endpt⟩
  · rintro ⟨prime,lo,hx,hi⟩
    obtain ⟨j,a,bound,left,right⟩ := row_contains (b:=b) 509 lo hi
    refine ⟨j,List.mem_reverse.mpr ((index_interval j).mpr ⟨a,bound⟩),Finset.mem_toList.mpr ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨left,le_min hx right⟩,prime⟩

/-- Every actual high prime occurs once. In particular a divisor cannot contain
a repeated prime arising from adjacent arithmetic bands. -/
theorem highPrimes_nodup (b x : ℕ) : (highPrimes b x).Nodup := by
  rw [high_rows,List.nodup_flatMap]
  have unique : indices.reverse.Nodup := List.nodup_reverse.mpr <|
    (List.nodup_range 509).map (fun i k (eq : 3+i=3+k) => by omega)
  constructor
  · intro j _
    exact Finset.nodup_toList _
  · apply unique.imp
    intro j k different p jp kp
    have h1 := primeCharge_of_mem (Finset.mem_toList.mp jp)
    have h2 := primeCharge_of_mem (Finset.mem_toList.mp kp)
    exact different (by omega)

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.mem_highPrimes
#print axioms Fleet687.Rosser.HornerBound.highPrimes_nodup
