import StreamRelabel324f

namespace StreamRelabel324f
open WitegForest WitegPricesRun WitegDirective

def Widens (F : Nat → Nat → Bool) : Prop :=
  ∀ price c s d, 2 ≤ d → d < 9 → action F price c s d = .done →
    action F price c s 8 = .done

theorem keeps_success (F : Nat → Nat → Bool) (h : Widens F) (price : Nat → Fraction)
    (c : Config) (s : State) (d : Nat) (hd : d < 9) (ok : action F price c s d ≠ .failed) :
    action F price c s (mark d) = action F price c s d := by
  by_cases low : d < 2
  · simp [mark,low]
  · rw [show mark d = 8 by simp [mark,low]]
    have bound : 2 ≤ d := by omega
    cases hc : action F price c s d with
    | failed => exact False.elim (ok hc)
    | done => exact h price c s d bound hd hc
    | next xs =>
      have nz : d ≠ 0 := by omega
      have no : d ≠ 1 := by omega
      simp only [action, if_neg nz, WitegStrictPools.forceNat_eq, if_neg no] at hc
      split at hc <;> contradiction

theorem run_rel {F : Nat → Nat → Bool} (wide : Widens F)
    {w e cut old new : Nat} {m : Mode} (ab : Rel old new)
    (ok : WitegDyadicSingle.run F w e m cut old = true) :
    WitegDyadicSingle.run F w e m cut new = true := by
  simp only [WitegDyadicSingle.run, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq,
    Bool.and_eq_true, beq_iff_eq] at ok ⊢
  refine ⟨ok.1, ?_⟩
  obtain ⟨z, rz, hz⟩ := decode_sim F _ _ (keeps_success F wide _ _) (e+2) _ old new 0 ab ok.2
  simpa [rz.zero_right rfl] using hz

#print axioms keeps_success
#print axioms run_rel
end StreamRelabel324f
