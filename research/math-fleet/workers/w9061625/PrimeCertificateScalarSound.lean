import PrimeCertificateQuadraticSound

namespace PartitionPrimeCertificate

private theorem scalarMulEq {n a b c d : Nat} (h : a%n=b%n) (k : c%n=d%n) :
    a*c%n=b*d%n := by rw [Nat.mul_mod a,Nat.mul_mod b,h,k]

private theorem scalarDrop {n a e : Nat} (hit : a^e%n=1%n) (k : Nat) :
    a^(k+e)%n=a^k%n := by
  rw [Nat.pow_add,Nat.mul_mod,hit,Nat.mul_mod_mod,Nat.mul_one,Nat.mod_mod]

private theorem scalarSubtract {n a L : Nat} (ret : a^L%n=1%n)
    (i j : Nat) (le : i ≤ j) (bound : j ≤ L) (eq : a^i%n=a^j%n) :
    a^(j-i)%n=a^0%n := by
  have z := scalarMulEq eq (rfl : a^(L-i)%n = a^(L-i)%n)
  rw [← Nat.pow_add,← Nat.pow_add,show i+(L-i)=L by omega,
    show j+(L-i)=(j-i)+L by omega,scalarDrop ret] at z
  simp only [Nat.pow_zero]
  exact z.symm.trans ret

private theorem allNonmultiples {n a L : Nat} (ret : a^L%n=1) {d : Nat}
    (big : 1<d) (div : d ∣ n) {i : Nat} (le : i≤L) :
    ¬ d ∣ a^i%n := by
  intro h
  have z := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mod_mod_of_dvd _ div] at z
  have hi := Nat.dvd_of_mod_eq_zero z
  have hd : d ∣ a^L := by
    rw [show L = i+(L-i) by omega,Nat.pow_add]
    exact Nat.dvd_trans hi (Nat.dvd_mul_right _ _)
  have one : a^L % d = 1 := by
    rw [← Nat.mod_mod_of_dvd _ div,ret,Nat.mod_eq_of_lt big]
  rw [Nat.mod_eq_zero_of_dvd hd] at one
  omega

/-- A full Lucas certificate exhausts the n-1 nonzero residue classes. If a
proper divisor d>1 existed, neither d nor 0 could occur among those powers. -/
theorem scalarLucas (n a : Nat) (big : 1 < n) (ret : a^(n-1)%n = 1)
    (proper : ∀ q, ByDivisors q → q ∣ n-1 → a^((n-1)/q)%n ≠ 1) : ByDivisors n := by
  let L := n-1
  let v := fun i : Nat => a^i%n
  have identity : v 0=1 := by simp [v,Nat.mod_eq_of_lt big]
  have hit : v L=v 0 := ret.trans identity.symm
  have retMod : a^L%n=1%n := ret.trans (Nat.mod_eq_of_lt big).symm
  have sub : ∀ i j, i ≤ j → j ≤ L → v i=v j → v (j-i)=v 0 := scalarSubtract retMod
  have mult (e : Nat) (h : v e=v 0) (j : Nat) : v (e*j)=v 0 := by
    have h' : a^e%n=1%n := by simpa only [v,Nat.pow_zero] using h
    induction j with
    | zero => simp
    | succ j ih =>
      change a^(e*j.succ)%n = _
      rw [Nat.mul_succ,scalarDrop h']
      exact ih
  have proper' (q : Nat) (hq : ByDivisors q) (div : q ∣ L) : v (L/q) ≠ v 0 :=
    fun eq => proper q hq div (eq.trans identity)
  have minimum := firstReturnExact (by dsimp [L]; omega : 0<L) hit sub mult proper'
  refine ⟨big,fun d dvd => ?_⟩
  by_cases unit : d=1
  · exact Or.inl unit
  by_cases self : d=n
  · exact Or.inr self
  have le := Nat.le_of_dvd (by omega : 0<n) dvd
  have large : 1<d := by
    by_cases z : d=0
    · simp [z] at dvd
      omega
    · omega
  let xs := (List.range L).map v
  have inj {i j : Nat} (hi : i<L) (hj : j<L) (eq : v i=v j) : i=j := by
    by_cases lt : i<j
    · have := minimum (j-i) (by omega) (sub i j (by omega) (by omega) eq)
      omega
    · by_cases lt' : j<i
      · have := minimum (i-j) (by omega) (sub j i (by omega) (by omega) eq.symm)
        omega
      · omega
  have nd : xs.Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp_of_mem fun hi hj notEq eq =>
      notEq (inj (List.mem_range.mp hi) (List.mem_range.mp hj) eq))
  have notDiv {u : Nat} (hu : u∈xs) : ¬ d ∣ u := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact allNonmultiples ret large dvd (Nat.le_of_lt (List.mem_range.mp hi))
  have noD : d ∉ xs := fun h => notDiv h (Nat.dvd_refl d)
  have no0 : 0 ∉ xs := fun h => notDiv h (Nat.dvd_zero d)
  have two : (0::d::xs).Nodup := List.nodup_cons.mpr ⟨by simp [no0,show 0≠d by omega],
    List.nodup_cons.mpr ⟨noD,nd⟩⟩
  have inside : (0::d::xs) ⊆ List.range n := by
    intro z member
    rcases List.mem_cons.mp member with eq|member
    · exact List.mem_range.mpr (by omega)
    rcases List.mem_cons.mp member with eq|member
    · exact List.mem_range.mpr (by omega)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have many := two.length_le_of_subset inside
  simp only [xs,L,List.length_cons,List.length_map,List.length_range] at many
  omega


/-- The complete core rule bundle instantiates certificates without Mathlib. -/
theorem coreLucas : LucasRules ByDivisors where
  toFactorRules := naturalFactorRules
  two := by
    refine ⟨by decide, fun u hd => ?_⟩
    have le := Nat.le_of_dvd (by decide : 0 < 2) hd
    have nz : u ≠ 0 := by
      intro z
      simp [z] at hd
    omega
  lucas := scalarLucas

end PartitionPrimeCertificate
