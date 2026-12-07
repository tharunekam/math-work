import FiveRed166

namespace W117Five166
open Green17Bridge

theorem guardModels (f : Nat → Bool) (c : CNF.Clause Nat) (reds blues : List Nat)
    (rcheck : reds.all (fun i => decide ((i, false) ∈ c)) = true)
    (bcheck : blues.all (fun i => decide ((i, true) ∈ c)) = true)
    (excludes : (∀ i ∈ reds, f i = true) → (∀ i ∈ blues, f i = false) → False) :
    c.eval f = true := by
  by_contra no
  apply excludes
  · intro i hi
    cases h : f i with
    | true => rfl
    | false =>
      exfalso
      apply no
      exact List.any_eq_true.mpr ⟨(i, false), of_decide_eq_true (List.all_eq_true.mp rcheck i hi), by simp [h]⟩
  · intro i hi
    cases h : f i with
    | false => rfl
    | true =>
      exfalso
      apply no
      exact List.any_eq_true.mpr ⟨(i, true), of_decide_eq_true (List.all_eq_true.mp bcheck i hi), by simp [h]⟩

def row21603 : CNF.Clause Nat := [(170, false), (203, false), (229, false), (248, false), (261, false)]

def row21604 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, false)]

def row21605 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, false)]

def row21606 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, false)]

def row21607 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, false)]

def row21608 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, false)]

def row21609 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, false)]

def row21610 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, true), (239, false)]

def row21611 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, true), (239, true), (233, false)]

def row21612 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, true), (239, true), (233, true), (236, false)]

def row21613 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, true), (239, true), (233, true), (236, true), (242, false)]

def row21614 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, false)]

def row21615 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, false)]

def row21616 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, false)]

def row21617 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, false)]

def row21618 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, true), (233, false)]

def row21619 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, true), (233, true), (257, false)]

def row21620 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, true), (233, true), (257, true), (251, false)]

def row21621 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, true), (233, true), (257, true), (251, true), (191, false)]

def row21622 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, false)]

def row21623 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, false)]

def row21624 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, false)]

def row21625 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, false)]

def row21626 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, false)]

def row21627 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, false)]

def row21628 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, true), (223, false)]

def row21629 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, true), (223, true), (214, false)]

def row21630 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, true), (223, true), (214, true), (216, false)]

def row21631 : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, true), (223, true), (214, true), (216, true), (222, false)]

theorem prependProof (f : Nat → Bool) (c : CNF.Clause Nat) (cs : List (CNF.Clause Nat))
    (hc : c.eval f = true) (hs : ∀ x ∈ cs, x.eval f = true) : ∀ x ∈ c :: cs, x.eval f = true := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact hc
  · exact hs x h

end W117Five166
