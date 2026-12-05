import W51ThreeLower
import W51EasternSynchronization

/-! Exact eastern triple classification given the coverage of all other words. -/

namespace W51.ThreePhysical

open W51.ThreeWitness W51.Word13

/-- The classification holds as soon as the finite catalogue has been covered. -/
theorem classification (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (checked : ∀ k, k<64 → Page k) (w : Nat) (hw : w<16384) :
    (∃ z, ∀ A c, A+14≤3934 → History s w A c → read s (A+14) c=z) ↔ w=12 ∨ w=8204 := by
  constructor
  · rintro ⟨z,h⟩
    apply Classical.byContradiction
    intro neither
    obtain ⟨a,b,c,d,ha,hb,wa,wb,ne⟩ := coverage s start update checked 3934 (by decide) w hw
      (fun e => neither (Or.inl e)) (fun e => neither (Or.inr e))
    exact ne ((h a c ha wa).trans (h b d hb wb).symm)
  · rintro (rfl|rfl)
    · refine ⟨5,fun A c _ h => ?_⟩
      obtain ⟨a,b,d⟩ := W51.EasternSynchronization.fourteen s update A c false h
      simp [read,a,b,d,Bool.toNat]
    · refine ⟨4,fun A c _ h => ?_⟩
      obtain ⟨a,b,d⟩ := W51.EasternSynchronization.fourteen s update A c true h
      simp [read,a,b,d,Bool.toNat]

#print axioms classification
end W51.ThreePhysical
