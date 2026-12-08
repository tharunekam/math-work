import SeedResidual2501
import SeedMarkedScalar
import SeedSuffixCubicComponent

/-! Two additional gcd calculations give the marked-row cost needed for the
stronger pure bound, including when the total valuation can be odd. -/
namespace SeedResidualPure

set_option exponentiation.threshold 1600000

private theorem extra : [2501,2505].all ResidualTable.excludes=true := by decide +kernel

theorem floor2509 {q c s : Nat} (large : 1<q) (divisor : q∣53^786432+1)
    (res : q%524288=1) (form : q+1=2*c*53^s) : 2509 ≤ c := by
  have prev := SeedResidual2501.bound large divisor res form
  have congr := ResidualCofactor.mod_four res form
  by_cases done_ : 2509 ≤ c
  · exact done_
  · have mem : c ∈ [2501,2505] := by simp; omega
    have g := beq_iff_eq.mp ((List.all_eq_true.mp extra) c mem)
    exact False.elim (ResidualCofactor.excluded_by_gcd large divisor g form)

private theorem numerical {t D : Nat} (walk : 262144 ≤ SeedSuffixCubic.run 262144 t D)
    (budget : 2*786432000000002*5017^t ≤ 53^D+1) : 42 ≤ D := by
  by_cases done_ : 42≤D
  · exact done_
  · have cap : D≤41 := by omega
    have power := Nat.pow_le_pow_right (by decide : 0<53) cap
    have bound : 53^41+1 < 2*786432000000002*5017^15 := by decide +kernel
    have ht : t<15 := by
      by_cases ht' : t<15
      · exact ht'
      · have cost := Nat.mul_le_mul_left (2*786432000000002)
            (Nat.pow_le_pow_right (by decide : 0<5017) (show 15≤t by omega))
        omega
    have tables : ∀ i : Fin 15, SeedSuffixCubic.run 262144 i.val 41 < 262144 := by decide +kernel
    have v := tables ⟨t,ht⟩
    change SeedSuffixCubic.run 262144 t 41 < 262144 at v
    have up := SeedSuffixCubic.run_mono 262144 t cap
    omega

theorem component {rows : List (Nat × Nat)} {m : Nat} (degree : m=262144)
    (seed : ∀ v ∈ rows, 1<v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1%524288=1)
    (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1=2*c*53^v.2)
    (factorization : 53^m+1=2*(rows.map Prod.fst).prod)
    (stronger : ∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) : (rows.map Prod.snd).sum+42≤m := by
  have positive : 0<m := by omega
  obtain ⟨p,marked,_,residuals⟩ := SeedSuffixCubicComponent.inputs positive seed form factorization
  have big (v : Nat × Nat) (hv : v∈rows) : 5017*53^v.2≤v.1 := by
    obtain ⟨c,eqn⟩ := form v hv
    obtain ⟨large,dvd,res⟩ := seed v hv
    have floor := floor2509 large dvd res eqn
    have pow : 0<53^v.2 := Nat.pow_pos (by decide)
    have mul := Nat.mul_le_mul_right (53^v.2) (show 5018≤2*c by omega)
    omega
  obtain ⟨t,count,walk,_,sum_le⟩ :=
    SeedSuffixCubic.counted_run factorization residuals marked (stronger p marked)
  have budget := SeedMarkedScalar.marked_scalar factorization big marked (stronger p marked)
  have power := Nat.mul_le_mul_left (2*786432000000002)
    (Nat.pow_le_pow_right (by decide : 0<5017) count)
  subst m
  have bound := numerical walk (Nat.le_trans power budget)
  omega

end SeedResidualPure
