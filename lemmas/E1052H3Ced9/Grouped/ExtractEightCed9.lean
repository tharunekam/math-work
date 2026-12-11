import ChunkEightCed9
namespace E1052H3Ced9.Grouped
open WitegNumericInstructions

theorem each {mode : WitegForest.Mode} {ws cs : List Nat}
    (h : verify mode ws cs = true) :
    ∀ w c, (w,c) ∈ ws.zip cs → test mode w c = true := by
  induction ws generalizing cs with
  | nil => simp
  | cons a rest ih =>
    cases cs with
    | nil => contradiction
    | cons b tail =>
      simp only [verify,Bool.and_eq_true] at h
      intro w c mem
      rcases List.mem_cons.mp mem with first | later
      · have eq : w = a ∧ c = b := Prod.mk.inj first
        rcases eq with ⟨rfl,rfl⟩
        exact h.1
      · exact ih h.2 w c later

theorem row12097 : test .ordinary 12097 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true :=
  each chunkEightCed9 12097 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 (by decide +kernel)
#print axioms row12097

theorem row12721 : test .ordinary 12721 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true :=
  each chunkEightCed9 12721 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 (by decide +kernel)
#print axioms row12721

theorem row16229 : test .ordinary 16229 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27 = true :=
  each chunkEightCed9 16229 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27 (by decide +kernel)
#print axioms row16229

theorem row18401 : test .ordinary 18401 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a = true :=
  each chunkEightCed9 18401 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a (by decide +kernel)
#print axioms row18401

theorem row19289 : test .ordinary 19289 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true :=
  each chunkEightCed9 19289 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 (by decide +kernel)
#print axioms row19289

theorem row20021 : test .ordinary 20021 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true :=
  each chunkEightCed9 20021 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 (by decide +kernel)
#print axioms row20021

theorem row23173 : test .ordinary 23173 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true :=
  each chunkEightCed9 23173 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 (by decide +kernel)
#print axioms row23173

theorem row23669 : test .ordinary 23669 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true :=
  each chunkEightCed9 23669 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 (by decide +kernel)
#print axioms row23669

end E1052H3Ced9.Grouped
