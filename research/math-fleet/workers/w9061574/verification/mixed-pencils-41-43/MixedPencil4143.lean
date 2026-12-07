import MixedPencil4143Data

namespace Erdos203Work.MixedPencil4143

open PeriodicDiagonal StripeCertificate

private theorem pencil {q d : ℕ} (hq : 0 < q)
    (family : Fin q → AffineFiber) (pick : Fin q → Fin q → Fin q)
    (facts : ∀ i, FastValid21 A m (family i) ∧ Stable q (family i))
    (cover : ∀ i j : Fin q,
      (9+H*i.val+d*(1+H*j.val)) % q = 0 ∨
        let r := family (pick i j)
        (r.a*(9+H*i.val)+r.b*(1+H*j.val)) % r.n = r.c % r.n)
    (u v : ℕ) :
    9+H*u+d*(1+H*v) ≡ 0 [MOD q] ∨
      Protected A m (2^(9+H*u)*3^(1+H*v)) := by
  let i : Fin q := ⟨u%q, Nat.mod_lt _ hq⟩
  let j : Fin q := ⟨v%q, Nat.mod_lt _ hq⟩
  rcases cover i j with h | h
  · left
    have him : i.val ≡ u [MOD q] := Nat.mod_mod _ _
    have hjm : j.val ≡ v [MOD q] := Nat.mod_mod _ _
    have hline := ((him.mul_left H).add_left 9).add (((hjm.mul_left H).add_left 1).mul_left d)
    apply hline.symm.trans
    simpa only [Nat.ModEq, Nat.zero_mod] using h
  · right
    let r := family (pick i j)
    obtain ⟨valid,periods⟩ := facts (pick i j)
    have test : RowCheck r (9+H*i.val) (1+H*j.val) (H*q) :=
      ⟨h,periods.1,periods.2⟩
    have got := row_cell (valid_of_fast21 valid) test (u/q) (v/q)
    have lift (a t : ℕ) : a+H*(t%q)+(H*q)*(t/q) = a+H*t := by
      calc
        _ = a+H*(t%q+q*(t/q)) := by ring
        _ = _ := by rw [Nat.mod_add_div]
    simpa only [i,j,lift] using got

/-- The two individually incomplete high-coordinate pencils and the mixed divisor 3527
protect the entire infinite exponent cell above (9,1). -/
theorem cell (u v : ℕ) : Protected A m (2^(9+H*u)*3^(1+H*v)) := by
  rcases pencil (q:=41) (d:=24) (by decide) first firstPick firstFacts firstCover u v with h | h
  · rcases pencil (q:=43) (d:=6) (by decide) second secondPick secondFacts secondCover u v with j | j
    · let k:=9+H*u
      let l:=1+H*v
      have hA : 41 ∣ k+24*l := Nat.modEq_zero_iff_dvd.mp h
      have hB : 43 ∣ k+6*l := Nat.modEq_zero_iff_dvd.mp j
      have hA' : 41 ∣ k+393*l := by omega
      have hB' : 43 ∣ k+393*l := by omega
      have both : 1763 ∣ k+393*l :=
        (show Nat.Coprime 41 43 by decide).mul_dvd_of_dvd_of_dvd hA' hB'
      apply mixed.protected_of_hit (valid_of_fast21 mixedFacts)
      change 1*k+393*l ≡ 0 [MOD 1763]
      simpa only [one_mul] using Nat.modEq_zero_iff_dvd.mpr both
    · exact j
  · exact h

theorem nonprime (s u v : ℕ) :
    ¬ Nat.Prime (2^(9+H*u)*3^(1+H*v)*(m+A*s)+1) := by
  let C := 2^(9+H*u)*3^(1+H*v)
  change ¬ Nat.Prime (C*(m+A*s)+1)
  obtain ⟨p,hp,hle,hA,hseed⟩ := cell u v
  have hbase : p ∣ C*m+1 := hseed
  have hmore : p ∣ C*(A*s) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA s) C
  have hall : p ∣ C*(m+A*s)+1 := by
    rw [Nat.mul_add, add_right_comm (C*m) (C*(A*s)) 1]
    exact dvd_add hbase hmore
  have hc : 0<C := by dsimp [C]; positivity
  have hmle : m+A*s ≤ C*(m+A*s) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (m+A*s) (show 1≤C by omega)
  intro hp'
  rcases (Nat.dvd_prime hp').mp hall with hh | hh <;> omega

end Erdos203Work.MixedPencil4143
