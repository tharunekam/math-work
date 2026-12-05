module
prelude
public import SquareProfiles
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression
open A154258.FiftyCore

theorem residual_mod (p z : Nat) :
    p%966 = ((p+z)%966 + 966 - z%966)%966 := by
  have hz := Nat.le_of_lt (Nat.mod_lt z (by decide : 0<966))
  have zero : (z+(966-z%966))%966=0 := by
    rw [← Nat.mod_add_mod z 966]
    have hz' : z%966+(966-z%966)=966 := by omega
    rw [hz']
    decide
  rw [Nat.add_sub_assoc hz, Nat.mod_add_mod, Nat.add_assoc,
    ← Nat.add_mod_mod p, zero, Nat.add_zero]

theorem obstruction966 {r p t : Nat} (profile : ∀ i : Fin 48, atIndex r i.val = true)
    (total : (p+(fibPair t).1^2)%966 = r) :
    ∃ q : Nat, 1 < q ∧ q ∣ p ∧ q ≠ p := by
  let i : Fin 48 := ⟨t%48, Nat.mod_lt _ (by decide)⟩
  have h := congrArg Prod.fst (reduce_period (m:=966) (T:=48) (by decide) t)
  change (fibPair t).1%966 = (residues 966 i.val).1 at h
  have hr := residual_mod p ((fibPair t).1^2)
  rw [total, Nat.pow_mod, h] at hr
  have hcheck := profile i
  change blocked ((r+966-((residues 966 i.val).1^2)%966)%966) = true at hcheck
  rw [← hr] at hcheck
  simp only [blocked, decide_eq_true_eq] at hcheck
  obtain ⟨cover,n2,n3,n7,n23⟩ := hcheck
  have factor (q : Nat) (large : 1 < q) (small : q<966) (d : q∣966)
      (div : (p%966)%q=0) (ne : p%966≠q) : ∃ k : Nat, 1<k ∧ k∣p ∧ k≠p := by
    refine ⟨q,large,Nat.dvd_of_mod_eq_zero (by simpa only [Nat.mod_mod_of_dvd _ d] using div),?_⟩
    intro eq
    subst p
    exact ne (Nat.mod_eq_of_lt small)
  rcases cover with d | d | d | d
  · exact factor 2 (by decide) (by decide) (by decide) d n2
  · exact factor 3 (by decide) (by decide) (by decide) d n3
  · exact factor 7 (by decide) (by decide) (by decide) d n7
  · exact factor 23 (by decide) (by decide) (by decide) d n23

end A154258.SquareProgression
#print axioms A154258.SquareProgression.obstruction966
