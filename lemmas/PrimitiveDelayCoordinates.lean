import lemmas.PrimitiveDelayBase
import lemmas.PrimitiveDelayObstructions
import lemmas.PrimitiveNormSurjectivity

/-! Simultaneous obstruction of all exponents below D. The finite list of
auxiliary prime squares depends on D alone. The selector depth k contributes
only the base modulus 5^(2*k+1). -/

namespace PrimitiveSelector

private def offsetAt (i : Nat) : Nat := 4^(i%2)*25^(i/2)
private noncomputable def primeAt (D i : Nat) : Nat := delayPrime D (i%2) (i/2)
private noncomputable def localTarget (D i : Nat) : Nat := offsetAt i + primeAt D i - 25^D

/-- Realize a prescribed unit residue by two squares modulo the prime square. -/
private theorem primeSquareCoordinates {q a : Nat} (pr : PrimeByDivisors q)
    (odd : q%2=1) (unit : q.Coprime a) :
    ∃ x y : Int, ((q^2 : Nat) : Int) ∣ ((9+a : Nat) : Int) - (9+x^2+y^2) := by
  have nz : ¬(q : Int) ∣ (a : Int) := by
    intro h
    have hd := Nat.dvd_gcd (Nat.dvd_refl q) (Int.ofNat_dvd.mp h)
    change q.gcd a = 1 at unit
    rw [unit] at hd
    have le := Nat.le_of_dvd (by decide : 0 < 1) hd
    have gt := pr.1
    omega
  obtain ⟨x,y,⟨z,hz⟩⟩ := binaryNormPrimePower pr odd (a : Int) nz 1
  refine ⟨x,y,z,?_⟩
  simp only [Int.natCast_add,Int.natCast_pow]
  change (9+(a:Int))-(9+x^2+y^2)=(q:Int)^2*z
  change (a:Int)-(x^2+y^2)=(q:Int)^2*z at hz
  omega

private theorem localPair (D i : Nat) (hi : i < 2*D) :
    ∃ x y : Int, ((primeAt D i ^ 2 : Nat) : Int) ∣
      ((9+localTarget D i : Nat) : Int) - (9+x^2+y^2) := by
  have four := delayPrime_mod_four D (i%2) (i/2)
  have odd : delayPrime D (i%2) (i/2)%2=1 := by omega
  apply primeSquareCoordinates (delayPrime_prime D (i%2) (i/2)) odd
  exact delayIndexedUnit D i hi

private noncomputable def delayCoords (D i : Nat) : Int × Int :=
  if hi : i < 2*D then
    let pair := localPair D i hi
    (Classical.choose pair, Classical.choose (Classical.choose_spec pair))
  else (0,0)

private noncomputable def obstructionRow (D i : Nat) : WeightedNormRow :=
  ⟨primeAt D i ^ 2, 1, 9+localTarget D i, (delayCoords D i).1, (delayCoords D i).2⟩

private theorem obstruction_valid (D i : Nat) (hi : i < 2*D) : (obstructionRow D i).Valid := by
  have h := Classical.choose_spec (Classical.choose_spec (localPair D i hi))
  simpa only [WeightedNormRow.Valid,obstructionRow,delayCoords,dif_pos hi,Int.natCast_one,Int.one_mul]
    using h

/-- Product of all auxiliary q². This number is independent of the later
5-adic depth, including D=0 where the empty product is 1. -/
noncomputable def delayConstant (D : Nat) : Nat :=
  ((List.range (2*D)).map (fun i => primeAt D i ^ 2)).prod

noncomputable def delayModulus (D k : Nat) : Nat := 8*5^(2*k+1)*delayConstant D

private noncomputable def delayRows (D k : Nat) : List WeightedNormRow :=
  [baseEight,delayFive D k] ++ (List.range (2*D)).map (obstructionRow D)

private theorem rowModuli (D k : Nat) :
    (delayRows D k).map WeightedNormRow.modulus =
      [8,5^(2*k+1)] ++ (List.range (2*D)).map (fun i => primeAt D i ^ 2) := by
  simp only [delayRows,List.map_append,List.map_cons,List.map_nil,List.map_map]
  rfl

private theorem rowProduct (D k : Nat) :
    ((delayRows D k).map WeightedNormRow.modulus).prod = delayModulus D k := by
  rw [rowModuli,List.prod_append_nat]
  simp only [List.prod_cons,List.prod_nil,Nat.mul_one,delayModulus,delayConstant]

private theorem rowPairwise (D k : Nat) :
    ((delayRows D k).map WeightedNormRow.modulus).Pairwise Nat.Coprime := by
  rw [rowModuli]
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_, by simp⟩
    intro m hm
    have eq : m=5^(2*k+1) := by simpa using hm
    rw [eq]
    exact (by decide : Nat.Coprime 8 5).pow_right _
  · apply List.pairwise_map.mpr
    apply (@List.nodup_range (2*D)).imp
    intro i j neq
    exact ((delayPrimeIndexCoprime D neq).pow_left 2).pow_right 2
  · intro m hm n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    obtain ⟨h89,h5⟩ := Nat.coprime_mul_iff_right.mp (delayPrimeBase D (i%2) (i/2))
    obtain ⟨h8,_⟩ := Nat.coprime_mul_iff_right.mp h89
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact h8.symm.pow_right 2
    · exact (h5.symm.pow_left _).pow_right 2

private theorem allRows (D k : Nat) (P : WeightedNormRow → Prop)
    (h₈ : P baseEight) (h₅ : P (delayFive D k)) (hi : ∀ i, i<2*D → P (obstructionRow D i)) :
    ∀ r ∈ delayRows D k, P r := by
  intro r hr
  rcases List.mem_append.mp hr with base | aux
  · have eqs : r=baseEight ∨ r=delayFive D k := by simpa using base
    rcases eqs with rfl | rfl
    · exact h₈
    · exact h₅
  · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp aux
    exact hi i (List.mem_range.mp mem)

/-- Shift the reference norm 9+v to T+v in a modular equality. -/
private theorem shiftNorm {T v a m : Nat} (ha : T ≤ a)
    (eq : (9+v)%m = (9+(a-T))%m) : (T+v)%m = a%m := by
  obtain ⟨i,j,h⟩ := Nat.mod_eq_mod_iff.mp eq
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

/-- For fixed D and every k>D the same auxiliary prime squares exclude
all lower offsets. The natural coordinates occupy one exact CRT rectangle. -/
theorem delay_finite_congruences (D k B : Nat) (hk : D < k) :
    ∃ x y : Nat, B ≤ x ∧ x < B+delayModulus D k ∧ y < delayModulus D k ∧
      (25^D+x^2+y^2)%8=6 ∧ (25^D+x^2+y^2)%5^(2*k+1)=25^k ∧
      ∀ c d : Nat, c ≤ 1 → d < D →
        (25^D+x^2+y^2)%(delayPrime D c d)^2=(4^c*25^d+delayPrime D c d)%(delayPrime D c d)^2 := by
  have pos : ∀ r ∈ delayRows D k, 0 < r.modulus := by
    apply allRows D k (fun r : WeightedNormRow => 0 < r.modulus) (by decide)
      (show 0 < 5^(2*k+1) from Nat.pow_pos (by decide))
    intro i _
    exact Nat.pow_pos (Nat.zero_lt_of_lt (delayPrime_prime D (i%2) (i/2)).1)
  have valid := allRows D k WeightedNormRow.Valid baseEight_valid (delayFive_valid hk)
    (obstruction_valid D)
  obtain ⟨x,y,hx,hxx,hy,all⟩ := weighted_norm_crt (delayRows D k) B pos (rowPairwise D k) valid
  rw [rowProduct] at hxx hy
  have h8 : 1*(9+x^2+y^2)%8=6 := all baseEight (by simp [delayRows])
  have h5 : 1*(9+x^2+y^2)%5^(2*k+1)=(9+(25^k-25^D))%5^(2*k+1) :=
    all (delayFive D k) (by simp [delayRows])
  rw [Nat.one_mul] at h8 h5
  refine ⟨x,y,hx,hxx,hy,delay_success_mod_eight h8,delay_success_mod_five hk h5,?_⟩
  intro c d hc hd
  let i := 2*d+c
  have hi : i<2*D := by dsimp [i]; omega
  have ec : i%2=c := by dsimp [i]; omega
  have ed : i/2=d := by dsimp [i]; omega
  have cert := all (obstructionRow D i) (List.mem_append_right _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  change 1*(9+x^2+y^2)%(primeAt D i ^ 2)=(9+localTarget D i)%(primeAt D i ^ 2) at cert
  simp only [Nat.one_mul,localTarget,offsetAt,primeAt,ec,ed,Nat.add_assoc 9] at cert
  have T₂ : 25^D ≤ 4^c*25^d + delayPrime D c d := by
    have grow := delayPrime_large D c d
    have pos : 0 < 25^D := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at grow
    omega
  have norm := shiftNorm T₂ cert
  simpa only [Nat.add_assoc] using norm

/-- All second exponents below D are impossible, for every power of two
in the second root. The new coordinates realize the designated offset 25^D. -/
theorem delay_finite_coordinates (D k B : Nat) (hk : D < k) :
    ∃ x y : Nat, B ≤ x ∧ x < B+delayModulus D k ∧ y < delayModulus D k ∧
      (25^D+x^2+y^2)%8=6 ∧ (25^D+x^2+y^2)%5^(2*k+1)=25^k ∧
      ∀ c d a b : Nat, d < D → 25^D+x^2+y^2 ≠ 4^c*25^d+a^2+b^2 := by
  obtain ⟨x,y,hx,hxx,hy,h8,h5,rows⟩ := delay_finite_congruences D k B hk
  exact ⟨x,y,hx,hxx,hy,h8,h5,fun c d a b hd => excludesAllBelowDelay h8 rows hd a b⟩

#print axioms delay_finite_congruences
#print axioms delay_finite_coordinates
end PrimitiveSelector
