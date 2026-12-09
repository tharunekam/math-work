import Offset29Core
import Mathlib.Data.Nat.Factors

/-! Convert the finite residue certificate into literal unbounded weighted
witnesses at x = 6n for the registered Sierpiński hypotheses. -/
namespace Sierpinski.Offset29

private theorem product_eq (L : List ℕ) : product L=L.prod := by
  induction L with
  | nil => rfl
  | cons q L h => simp [product,h]

private theorem count_eq (L : List ℕ) :
    nonidentity L=(L.filter (fun q => q%29 != 1)).length := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    by_cases h : q%29=1 <;> simp [nonidentity,h,ih,Nat.add_comm]

theorem registered_cap_or_witness {p : ℕ} (hbase : p%278460=1) (hp : 15≤p)
    (hmask : (6588774 : ℕ).testBit (p%29)=true) :
    ((((p+29)/30).primeFactorsList).filter (fun q => q%29 != 1)).length ≤ cap (p%29) ∨
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  let n := (p+29)/30
  have h30 : p%30=1 := by
    rw [←Nat.mod_mod_of_dvd p (by decide : 30∣278460),hbase]
  have hn : 30*n=p+29 := by dsimp [n]; omega
  have npos : n≠0 := by omega
  have total : product n.primeFactorsList=n := (product_eq _).trans (Nat.prod_primeFactorsList npos)
  have nr : n%29=p%29 := by
    have eq : 30*n ≡ 1*n [MOD 29] := Nat.ModEq.mul_right n (by decide : 30≡1 [MOD 29])
    calc
      n%29 = (30*n)%29 := by simpa only [Nat.one_mul] using eq.symm
      _ = (p+29)%29 := congrArg (fun a : ℕ => a%29) hn
      _ = p%29 := Nat.add_mod_right _ _
  have mask_rows : ∀ i : Fin 29, (6588774 : ℕ).testBit i.val=true → i.val∈rows := by decide +kernel
  rcases cap_or_pair n.primeFactorsList (p%29)
      (mask_rows ⟨p%29,Nat.mod_lt _ (by decide)⟩ hmask) (by simpa only [total] using nr) with h | hit
  · exact Or.inl (by simpa only [count_eq] using h)
  · right
    obtain ⟨s,t,d,e,hs,ht,hd,he,h⟩ := hit
    have hoff : 5*(6*n)-p=29 := by omega
    refine ⟨6*n,by omega,by omega,s*d,t*e,Nat.mul_dvd_mul hs (total ▸ hd),
      Nat.mul_dvd_mul ht (total ▸ he),?_⟩
    rw [hoff]
    have du := Nat.ModEq.mul_left s (Nat.mod_modEq d 29).symm
    have ev := Nat.ModEq.mul_left t (Nat.mod_modEq e 29).symm
    rcases h with h | h
    · exact Or.inl (Nat.dvd_of_mod_eq_zero (Eq.trans (du.add ev) h))
    · exact Or.inr (Nat.dvd_of_mod_eq_zero (Eq.trans (du.add ((Nat.mod_modEq p 29).symm.mul ev)) h))

/-- Seven nonidentity prime factors anywhere in the shifted denominator give
an explicit registered divisor pair at every size. -/
theorem seven_factors {p : ℕ} (hbase : p%278460=1) (hp : 15≤p)
    (hmask : (6588774 : ℕ).testBit (p%29)=true)
    (seven : 7≤((((p+29)/30).primeFactorsList).filter (fun q => q%29 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  rcases registered_cap_or_witness hbase hp hmask with bound | yes
  · have caps : ∀ r : Fin 29, cap r.val≤6 := by decide +kernel
    have last := caps ⟨p%29,Nat.mod_lt _ (by decide)⟩
    omega
  · exact yes

end Sierpinski.Offset29
