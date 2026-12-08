import Force8191ForestRegistered

/-! The canonical supplier balance is from @adammcarter's reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1`. The target and the nine-prime
core are from @jeffreywong7's registered reduction containing this H1.
The forest estimate below bounds all other ordinary prime factors. -/
namespace Force8191Registered

private theorem core_numerator :
    (∏ p ∈ Force8191Supply.core, p+1) = Force8191Euler.eulerNum Force8191Euler.core := by
  decide +kernel

private theorem core_denominator :
    (∏ p ∈ Force8191Supply.core, p) = Force8191Euler.core.prod := by
  decide +kernel

private theorem split_product {n : ℕ} (s : Force8191Supply.OutsideData n) (f : ℕ → ℕ) :
    (∏ p ∈ Force8191Supply.P n, f p) =
      (∏ p ∈ Force8191Supply.core, f p) * (((Force8191Supply.outside n).toList.map f).prod) := by
  calc
    _ = (∏ p ∈ Force8191Supply.outside n, f p) * (∏ p ∈ Force8191Supply.core, f p) :=
      (Finset.prod_sdiff s.base).symm
    _ = _ := by rw [Finset.prod_map_toList, Nat.mul_comm]

/-- Split the stock kernel balance into the forced core and the residual forest. -/
private theorem split_balance {n : ℕ} (s : Force8191Supply.OutsideData n) :
    let V := (Force8191Supply.outside n).toList
    (2^(padicValNat 2 n)+1)*(41^(n.factorization 41)+1)*
      Force8191Euler.eulerNum Force8191Euler.core*Force8191Euler.eulerNum V =
      2*2^(padicValNat 2 n)*41^(n.factorization 41)*Force8191Euler.core.prod*V.prod := by
  let V := (Force8191Supply.outside n).toList
  have num : (∏ p ∈ Force8191Supply.P n, p+1) =
      Force8191Euler.eulerNum Force8191Euler.core * Force8191Euler.eulerNum V := by
    have h := split_product s (fun p => p+1)
    rw [core_numerator] at h
    exact h
  have den : (∏ p ∈ Force8191Supply.P n, p) = Force8191Euler.core.prod * V.prod := by
    simpa only [core_denominator,List.map_id'] using split_product s (fun p => p)
  have h := s.balance
  rw [num,den,Nat.pow_succ] at h
  simpa only [Nat.add_comm 1 (41^(n.factorization 41)),Nat.mul_assoc,Nat.mul_left_comm,
    Nat.mul_comm] using h

theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (h64 : 64 ≤ padicValNat 2 n)
    (he : 1048576 ∣ n.factorization 41) (s : Force8191Supply.OutsideData n) : 8191 ∣ n := by
  classical
  by_contra absent
  let V := (Force8191Supply.outside n).toList
  have positive : 0<V.prod := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro p hp
    have hm : p ∈ Force8191Supply.outside n := Finset.mem_toList.mp hp
    exact Nat.lt_trans (by decide : 0 < 5641) (s.large p hm))
  have h41n : 41 ∣ n := (by decide : 41 ∣ 41^2).trans (((hs 41).mpr rfl).2.2)
  have prime41 : Nat.Prime 41 := by norm_num
  have epos := prime41.factorization_pos_of_dvd hn.2.ne' h41n
  have elo := Nat.le_of_dvd epos he
  have hu : 2^32 ≤ 2^(padicValNat 2 n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hv : 41^4 ≤ 41^(n.factorization 41) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Force8191Euler.impossible hu hv V positive
    (Force8191ForestRegistered.outside_residual s absent) (split_balance s)

end Force8191Registered

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn hs ha h64 he h13 h127 h163 h1303 h3301 h3361 hsmall
  exact Force8191Registered.forced hn hs h64 he
    (Force8191Supply.supply hn hs ha h13 h127 h163 h1303 h3301 h3361 hsmall)
