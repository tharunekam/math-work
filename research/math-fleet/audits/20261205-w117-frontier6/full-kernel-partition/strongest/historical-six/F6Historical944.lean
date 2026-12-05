import SparseCore
import MathFleetF6Six3Original
namespace Green17Bridge.F6Historical944
open Sparse
open GreenHitting.MathFleetF6Six3
def boundary : List (Literal Nat) := [(261, true), (248, true), (241, false), (256, true), (214, true), (233, true), (217, true), (243, true), (179, true), (190, true), (213, true), (197, true), (216, true), (131, false)]
def historical : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, true), (205, false), (211, false), (214, true), (233, true), (187, false), (181, false), (199, false), (193, false), (217, true), (191, false), (207, false), (203, false), (215, false), (219, false), (223, false), (227, false), (243, true), (183, false), (175, false), (179, true), (190, true), (189, false), (213, true), (204, false), (200, false), (197, true), (140, true), (171, false), (176, false), (216, true), (131, false), (136, true)]
def rows : List Origin := [.guard (261, true), .guard (248, true), .guard (241, false), .guard (256, true), .guard (214, true), .guard (233, true), .guard (217, true), .guard (243, true), .guard (179, true), .guard (190, true), .guard (213, true), .guard (197, true), .guard (216, true), .guard (131, false), .red 0 212, .red 0 213, .red 0 216, .red 2 210, .red 2 211, .red 2 213, .red 2 214, .red 3 209, .red 3 213, .red 6 183, .red 6 190, .red 7 248, .red 8 179, .red 9 197, .red 9 213, .red 10 168, .red 10 179, .red 13 233, .red 14 213, .red 14 233, .red 15 181, .red 16 179, .red 16 180, .red 16 197, .red 16 199, .red 17 161, .red 18 179, .red 18 195, .red 19 177, .red 19 197, .red 19 216, .red 21 217, .red 22 167, .red 23 166, .red 25 164, .red 25 191, .red 26 163, .red 26 179, .red 26 189, .red 26 190, .red 29 213, .red 30 186, .red 33 145, .red 37 141, .red 37 179, .red 39 176, .red 41 172, .red 42 147, .red 43 173, .red 44 171, .red 45 151, .red 47 165, .red 50 146, .red 52 137, .red 57 132, .red 58 138, .red 65 124, .red 68 110, .red 70 119, .pair 31, .pair 60, .pair 64, .pair 80, .blue 4 131, .blue 7 116, .red 38 101, .red 38 136, .red 55 136, .blue 2 162, .blue 8 129, .red 6 129, .red 12 136, .red 34 127, .red 50 111, .red 70 91, .red 80 81, .blue 9 81, .red 18 121, .red 47 121, .red 60 121, .blue 7 111, .blue 7 143, .red 6 121, .red 21 135, .red 54 135, .red 57 155, .red 70 129, .blue 1 141, .blue 8 101, .red 36 153]
def negativeSix : CNF.Clause Nat := seed.map fun x => (x, false)
def projected : CNF Nat := ⟨(negativeSix :: rows.map Origin.clause).toArray⟩
def trace : List RUP.Step := [([], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 1, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105])]
theorem negativeSix_satisfied (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    negativeSix.eval f = true := by
  have hn := sixOriginal f hf
  by_contra he
  apply hn
  intro x hx
  cases h : f x with
  | true => rfl
  | false =>
    exfalso
    apply he
    apply List.any_eq_true.mpr
    exact ⟨(x, false), List.mem_map.mpr ⟨x, hx, rfl⟩, by simp [h]⟩
theorem boundary_excluded (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (hc : MatchesCube f boundary) : False := by
  have good : rows.all (Origin.valid boundary) = true := by decide +kernel
  have checked : RUP.replay projected.clauses trace = true := by decide +kernel
  have hsat : projected.eval f = true := by
    rw [CNF.eval, projected, List.all_toArray, List.all_eq_true]
    intro c hm
    rcases List.mem_cons.mp hm with h | h
    · subst c
      exact negativeSix_satisfied f hf
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact r.satisfied boundary f hf hc (List.all_eq_true.mp good r hr)
  exact Bool.noConfusion (hsat.symm.trans (RUP.sound projected trace checked f))
theorem historical944_excluded (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (hc : MatchesCube f historical) : False := by
  have covers : boundary.all (fun x => historical.contains x) = true := by decide +kernel
  exact boundary_excluded f hf (fun x hx => hc x (by simpa using List.all_eq_true.mp covers x hx))
end Green17Bridge.F6Historical944
#print axioms Green17Bridge.F6Historical944.boundary_excluded
#print axioms Green17Bridge.F6Historical944.historical944_excluded
