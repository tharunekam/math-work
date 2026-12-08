import PrimeCertificateCounting

namespace PartitionPrimeCertificate

theorem naturalFactorRules : FactorRules ByDivisors where
  noOne := fun q h div => by
    have := Nat.le_of_dvd (by decide : 0 < 1) div
    have := h.1
    omega
  mul := fun _ _ _ p div => by
    obtain ⟨r,s,hr,hs,eq⟩ := Nat.dvd_mul.mp div
    rcases p.2 r ⟨s,eq.symm⟩ with one | self
    · subst r
      simp at eq
      exact Or.inr (eq ▸ hs)
    · exact Or.inl (self ▸ hr)
  dividesPrime := fun _ _ hq hr div => by
    rcases hr.2 _ div with one | self
    · have := hq.1
      omega
    · exact self

private theorem primeOfNoSmall {n : Nat} (big : 1 < n)
    (no : ∀ d, 1 < d → d ∣ n → d*d ≤ n → False) : ByDivisors n := by
  refine ⟨big,fun r div => ?_⟩
  by_cases one : r = 1
  · exact Or.inl one
  by_cases equal : r = n
  · exact Or.inr equal
  obtain ⟨s,eq⟩ := div
  have rp : 1 < r := by
    by_cases z : r = 0
    · simp [z] at eq
      omega
    · omega
  have sp : 1 < s := by
    by_cases z : s = 0
    · simp [z] at eq
      omega
    · by_cases a : s = 1
      · simp [a] at eq
        omega
      · omega
  rcases Nat.le_total r s with le | le
  · exact False.elim (no r rp ⟨s,eq⟩ (eq ▸ Nat.mul_le_mul_left r le))
  · have form : n = s*r := eq.trans (Nat.mul_comm _ _)
    exact False.elim (no s sp ⟨r,form⟩ (form ▸ Nat.mul_le_mul_left s le))

private def grid : Nat → Nat → List Coords
  | 0, _ => []
  | a+1,b => ((List.range b).map fun j => (a,j)) ++ grid a b

private theorem gridLen (a b : Nat) : (grid a b).length = a*b := by
  induction a with
  | zero => simp [grid]
  | succ a ih => simp [grid,ih,Nat.succ_mul,Nat.add_comm]

private theorem gridMem {x y a b : Nat} (hx : x < a) (hy : y < b) : (x,y) ∈ grid a b := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases eq : x = a
    · subst x
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩))
    · exact List.mem_append.mpr (Or.inr (ih (by omega)))

private def value (d D : Nat) (g : Coords) (e : Nat) : Coords := qred d (qpow D g e)

private theorem dropReturn {d D : Nat} {g : Coords} {e : Nat}
    (hit : value d D g e = value d D g 0) (i : Nat) :
    value d D g (i+e) = value d D g i := by
  unfold value
  rw [qpow_add]
  calc
    _ = qred d (qmul D (qpow D g i) (qpow D g 0)) := qmul_congr rfl hit
    _ = _ := by simp [qpow,qmul]

private theorem subtractReturn {d D : Nat} {g : Coords} {L : Nat}
    (ret : value d D g L = value d D g 0) :
    ∀ i j, i ≤ j → j ≤ L → value d D g i = value d D g j →
      value d D g (j-i) = value d D g 0 := by
  intro i j le bounded eq
  have expanded := qmul_congr (D := D) eq (rfl : value d D g (L-i) = value d D g (L-i))
  change qred d (qmul D (qpow D g i) (qpow D g (L-i))) =
    qred d (qmul D (qpow D g j) (qpow D g (L-i))) at expanded
  rw [← qpow_add,← qpow_add] at expanded
  change value d D g (i+(L-i)) = value d D g (j+(L-i)) at expanded
  rw [show i+(L-i)=L by omega,show j+(L-i)=(j-i)+L by omega,dropReturn ret] at expanded
  exact expanded.symm.trans ret

private theorem multipleReturn {d D : Nat} {g : Coords} {e : Nat}
    (hit : value d D g e = value d D g 0) (j : Nat) :
    value d D g (e*j) = value d D g 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,dropReturn hit,ih]

private theorem lowerReduction {d n : Nat} (div : d ∣ n) (z : Coords) :
    qred d (qred n z) = qred d z := by
  apply Prod.ext <;> exact Nat.mod_mod_of_dvd _ div

private theorem lowerPow {d n : Nat} (div : d ∣ n) (D : Nat) (g : Coords) (e : Nat) :
    qred d (quadPow n D g e) = value d D g e := by
  rw [quadPow_correct,lowerReduction div]
  rfl

private theorem lowerSeparated {d n : Nat} (large : 1 < d) (div : d ∣ n) (z : Coords)
    (ok : separated n z = true) : qred d z ≠ qred d (1,0) := by
  intro eq
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  change z.1 % d = 1 % d at ex
  change z.2 % d = 0 % d at ey
  rw [Nat.mod_eq_of_lt large] at ex
  rw [Nat.zero_mod] at ey
  obtain ⟨s,hs⟩ := div
  have expr := Nat.div_add_mod z.1 d
  have left : d ∣ z.1+n-1 := ⟨z.1/d+s,by rw [Nat.mul_add]; omega⟩
  have both := Nat.dvd_gcd (show d ∣ n from ⟨s,hs⟩)
    (Nat.dvd_gcd left (Nat.dvd_of_mod_eq_zero ey))
  have gcdOne : n.gcd ((z.1+n-1).gcd z.2) = 1 := beq_iff_eq.mp ok
  rw [gcdOne] at both
  have := Nat.le_of_dvd (by decide : 0 < 1) both
  omega

/-- Standalone elementary N+1 primality criterion; independent of Mathlib,
finite fields, discriminant characters, and the cyclicity of any group. -/
theorem plusByDivisors (n D : Nat) (g : Coords) (fs : List (Nat × Nat))
    (known : ∀ f ∈ fs, ByDivisors f.1) (valid : plusValid n D g fs = true) :
    ByDivisors n := by
  simp only [plusValid,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at valid
  obtain ⟨⟨⟨big,prod⟩,hit⟩,excludes⟩ := valid
  apply primeOfNoSmall big
  intro d hd div small
  have ret : value d D g (n+1) = value d D g 0 := by rw [← lowerPow div,hit]; rfl
  have proper (q : Nat) (hq : ByDivisors q) (dv : q ∣ n+1) :
      value d D g ((n+1)/q) ≠ value d D g 0 := by
    obtain ⟨f,hf,eq⟩ := factorMember naturalFactorRules hq fs known (prod.symm ▸ dv)
    rw [← lowerPow div,← eq]
    exact lowerSeparated hd div _ (excludes f hf)
  have sub := subtractReturn ret
  have minimum := firstReturnExact (by omega : 0 < n+1) ret sub
    (fun _ h j => multipleReturn h j) proper
  have inside (i : Nat) (_ : i < n+1) : value d D g i ∈ grid d d :=
    gridMem (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have card := distinctReturnCount (grid d d) inside sub minimum
  rw [gridLen] at card
  omega

end PartitionPrimeCertificate
