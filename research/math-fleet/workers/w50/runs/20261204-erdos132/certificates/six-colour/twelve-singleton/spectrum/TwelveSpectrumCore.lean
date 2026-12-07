import TwelveSingletonCore
import Init.Data.List.Perm

namespace Erdos132.TwelveSingleton

def reportedSpectra : List (List Nat) :=
  [[1,3,12,12,15,23],[1,3,11,12,15,24],[1,3,12,12,14,24],[1,2,12,12,15,24]]

def spectrum (c : Card) (p q : List Nat) : List Nat :=
  (List.range 6).map fun h => (glued c p q).count h

/-- True exactly when the multiplicities of the six named hues can be put into
one of the four displayed multiplicity orders. -/
def inFamily (c : Card) (p q : List Nat) : Bool :=
  reportedSpectra.any fun row => decide ((spectrum c p q).Perm row)

def Tree.family : Tree → Bool
  | .leaf b => b.profiles.all fun p => b.profiles.all fun q => decide (p=q) || inFamily b.core p q
  | .fork _ a b => a.family && b.family

theorem family_lookup (tree : Tree) (key : Nat) (h : tree.family=true) :
    let b := tree.lookup key
    ∀ p ∈ b.profiles, ∀ q ∈ b.profiles, p ≠ q →
      ∃ row ∈ reportedSpectra, (spectrum b.core p q).Perm row := by
  induction tree with
  | leaf b =>
    intro p hp q hq ne
    have a := List.all_eq_true.mp h p hp
    have z := List.all_eq_true.mp a q hq
    have ok : inFamily b.core p q=true := by simpa [ne] using z
    obtain ⟨row,hr,ht⟩ := List.any_eq_true.mp ok
    exact ⟨row,hr,of_decide_eq_true ht⟩
  | fork t a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    by_cases lt : key<t
    · simpa [Tree.lookup,lt] using ia ha
    · simpa [Tree.lookup,lt] using ib hb

theorem compatible_spectrum {tree : Tree} {inputs : List Card}
    (forward : inputs.all (cardCheck tree)=true) (family : tree.family=true)
    {c d : Card} (hc : c∈inputs) (hd : d∈inputs) {i j : Nat} (hi : i<7) (hj : j<7)
    (same : face c i=face d j) (ne : profile c i≠profile d j) :
    ∃ row ∈ reportedSpectra, (spectrum (face c i) (profile c i) (profile d j)).Perm row := by
  obtain ⟨actual,hp⟩ := face_binding forward hc hi
  obtain ⟨_,hq⟩ := face_binding forward hd hj
  rw [←same] at hq
  obtain ⟨row,hr,eq⟩ :=
    family_lookup tree (routeKey (face c i)) family _ hp _ hq ne
  exact ⟨row,hr,actual ▸ eq⟩

structure SpectrumTotals where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  deriving DecidableEq

def SpectrumTotals.zero : SpectrumTotals := ⟨0,0,0,0⟩

def SpectrumTotals.plus (a b : SpectrumTotals) : SpectrumTotals :=
  ⟨a.first+b.first,a.second+b.second,a.third+b.third,a.fourth+b.fourth⟩

def SpectrumTotals.one (s : List Nat) : SpectrumTotals :=
  ⟨if s.Perm [1,3,12,12,15,23] then 1 else 0,
   if s.Perm [1,3,11,12,15,24] then 1 else 0,
   if s.Perm [1,3,12,12,14,24] then 1 else 0,
   if s.Perm [1,2,12,12,15,24] then 1 else 0⟩

/-- Index pairs are traversed with the smaller index first. Bucket validity
already checks that its stored pointed profiles are pairwise distinct. -/
def profilePairs (c : Card) : List (List Nat) → SpectrumTotals
  | [] => .zero
  | p::ps => ps.foldl (fun a q => a.plus (.one (spectrum c p q))) (profilePairs c ps)

def Tree.spectrumTotals : Tree → SpectrumTotals
  | .leaf b => profilePairs b.core b.profiles
  | .fork _ a b => a.spectrumTotals.plus b.spectrumTotals

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family_lookup
#print axioms Erdos132.TwelveSingleton.compatible_spectrum
