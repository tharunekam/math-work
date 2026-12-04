import AutomaticCutoff

/-! A tree-free Boolean traversal. The inductive proof supplies an ordinary
checked certificate for every success. The cutoff finder returns evidence for
the guard once, and the traversal visits surviving candidates directly. -/
set_option autoImplicit false

namespace SevenHigh.AutomaticCutoff.Direct
open SevenHigh

def raw (X : List Nat) (N U : Nat) : List Nat :=
  rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U

def skip (X : List Nat) (N p : Nat) : Bool :=
  fastSkip (X.filter (fun q => decide (N ≤ q))) (succProd X) X.prod p

def kept (X : List Nat) (N U : Nat) : List Nat :=
  (raw X N U).filter fun p => !(skip X N p)

def isHole (holes : List (List Nat × Nat)) (X : List Nat) (N : Nat) : Bool :=
  holes.any fun h => h.1 == X && h.2 == N

abbrev Selector (w : Nat) :=
  (X : List Nat) → Nat → Option {u : Nat // SevenHighStrong.sharpOk X u (w*u) = true}

def boundarySelector (w : Nat) : Selector w := fun X N =>
  let low := max 5 N
  let ok := fun u => SevenHighStrong.sharpOk X u (w*u)
  if hl : ok low = true then some ⟨low, hl⟩ else
    let H := RankPacking.roundCeiling N (RankPacking.ceiling X 512 low)
    let candidates := Packing.branchPrimes X low H
    let trials := (candidates.flatMap fun p => [p,p+1]) ++ [H]
    match h : trials.find? ok with
    | none => none
    | some u => some ⟨u, List.find?_some (p := ok) h⟩

def check {w : Nat} (sel : Selector w) (holes : List (List Nat × Nat)) :
    Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, X, N =>
    if isHole holes X N then true else
      match sel X N with
      | none => false
      | some u => N == u.val || (kept X N u.val).all (fun p => check sel holes fuel (p::X) (p+1))

def cert {w : Nat} (sel : Selector w) (holes : List (List Nat × Nat)) :
    Nat → List Nat → Nat → SharpCert
  | 0, _, _ => .cut
  | fuel+1, X, N =>
    if isHole holes X N then .cut else
      match sel X N with
      | none => .cut
      | some u => .node u.val (w*u.val) ((kept X N u.val).map
          fun p => (p, cert sel holes fuel (p::X) (p+1)))

theorem checked {w : Nat} (sel : Selector w) (holes : List (List Nat × Nat))
    (fuel : Nat) (X : List Nat) (N : Nat) (h : check sel holes fuel X N = true) :
    SevenHighStrong.sharpCheck holes fuel X N (cert sel holes fuel X N) = true := by
  induction fuel generalizing X N with
  | zero => simp [check] at h
  | succ f ih =>
    by_cases hh : isHole holes X N = true
    · simp only [cert, hh, ↓reduceIte, SevenHighStrong.sharpCheck]
      exact hh
    · cases hs : sel X N with
      | none => simp [check, hh, hs] at h
      | some u =>
        have hu := u.property
        simp only [check, hh, Bool.false_eq_true, ↓reduceIte, hs] at h
        simp only [cert, hh, Bool.false_eq_true, ↓reduceIte, hs, SevenHighStrong.sharpCheck,
          hu, Bool.true_and]
        rcases Bool.or_eq_true_iff.mp h with he | hr
        · exact Bool.or_eq_true_iff.mpr (.inl he)
        · apply Bool.or_eq_true_iff.mpr
          right
          apply Bool.and_eq_true_iff.mpr
          constructor
          · apply List.all_eq_true.mpr
            intro p hp
            change (skip X N p || _) = true
            by_cases hskip : skip X N p = true
            · exact Bool.or_eq_true_iff.mpr (.inl hskip)
            · apply Bool.or_eq_true_iff.mpr
              right
              have hk : p ∈ kept X N u.val := List.mem_filter.mpr ⟨hp, by simp [hskip]⟩
              exact List.any_eq_true.mpr ⟨(p,cert sel holes f (p::X) (p+1)), List.mem_map.mpr ⟨p,hk,rfl⟩, by simp⟩
          · apply List.all_eq_true.mpr
            intro b hb
            obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
            exact ih (p::X) (p+1) (List.all_eq_true.mp hr p hp)

end SevenHigh.AutomaticCutoff.Direct
#print axioms SevenHigh.AutomaticCutoff.Direct.checked
