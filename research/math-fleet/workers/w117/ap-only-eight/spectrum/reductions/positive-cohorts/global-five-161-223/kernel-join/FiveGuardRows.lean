import FiveRed

namespace W117Five161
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

def row21603 : CNF.Clause Nat := [(160, false), (222, false), (227, false), (241, false), (248, false), (261, false)]

def row21604 : CNF.Clause Nat := [(160, false), (222, false), (223, false), (241, false), (248, false), (261, false)]

def row21605 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (243, false), (248, false), (261, false)]

def row21606 : CNF.Clause Nat := [(160, false), (211, false), (222, false), (241, false), (248, false), (261, false)]

def row21607 : CNF.Clause Nat := [(160, false), (222, false), (231, false), (241, false), (248, false), (261, false)]

def row21608 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (247, false), (248, false), (261, false)]

def row21609 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, false)]

def row21610 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, false)]

def row21611 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, false)]

def row21612 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, false)]

def row21613 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, false)]

def row21614 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, true), (193, false)]

def row21615 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, true), (193, true), (213, false)]

def row21616 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, true), (193, true), (213, true), (163, false)]

def row21617 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, true), (193, true), (213, true), (163, true), (233, false)]

def row21619 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, true), (199, false)]

def row21620 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, true), (199, true), (195, false)]

def row21621 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, true), (199, true), (195, true), (207, false)]

def row21622 : CNF.Clause Nat := [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, true), (199, true), (195, true), (207, true), (239, false)]

theorem prependProof (f : Nat → Bool) (c : CNF.Clause Nat) (cs : List (CNF.Clause Nat))
    (hc : c.eval f = true) (hs : ∀ x ∈ cs, x.eval f = true) : ∀ x ∈ c :: cs, x.eval f = true := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact hc
  · exact hs x h

end W117Five161
