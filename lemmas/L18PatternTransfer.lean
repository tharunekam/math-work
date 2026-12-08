prelude
import L18PatternPeriod

/-! The least simultaneous period of the 263 labelled seed-divisibility tests. -/
namespace ExtendedSeed53Pattern

set_option maxRecDepth 16000 in
private theorem row_pos {d q : Nat} (mem : (d,q) ∈ ExtendedSeed53.seeds) : 0 < d := by
  have all : ExtendedSeed53.seeds.all (fun x => decide (0 < x.1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all (d,q) mem)

/-- Exact half-period descriptions of all labelled tests determine their full common translation group. -/
theorem shift_of_exponents (exactExponent : ∀ {d q : Nat}, (d,q) ∈ ExtendedSeed53.seeds →
    ∀ e : Nat, q ∣ 53^e+1 ↔ e % (524288*d) = 262144*d) (delta : Nat) :
    (∀ e d q : Nat, (d,q) ∈ ExtendedSeed53.seeds →
       (q ∣ 53^e+1 ↔ q ∣ 53^(e+delta)+1)) ↔ period ∣ delta := by
  constructor
  · intro all
    apply (CommonResiduePeriod.periods_dvd _ _).mpr
    intro k hk
    obtain ⟨⟨d,q⟩, mem, rfl⟩ := List.mem_map.mp hk
    have pos := row_pos mem
    apply (CommonResiduePeriod.shift_iff (n:=524288*d) (h:=262144*d) (by omega) delta).mp
    intro e
    exact (exactExponent mem e).symm.trans
      ((all e d q mem).trans (exactExponent mem (e+delta)))
  · intro h e d q mem
    have div := (CommonResiduePeriod.periods_dvd _ _).mp h (524288*d)
      (List.mem_map.mpr ⟨(d,q),mem,rfl⟩)
    have pos := row_pos mem
    have per := (CommonResiduePeriod.shift_iff (n:=524288*d) (h:=262144*d) (by omega) delta).mpr div e
    exact (exactExponent mem e).trans
      (per.trans (exactExponent mem (e+delta)).symm)

end ExtendedSeed53Pattern
