namespace W99.FixedDirect
open SevenFixed

/-- The absence of a successful cutoff causes a rejected branch. -/
def choose (a : Nat) (X : List Nat) (N : Nat) : Option Nat :=
  let low := max 5 N
  let ok := fun u => SevenFixedStrong.sharpOk (anchor := a) X u (16*u)
  let H := SevenHigh.RankPacking.roundCeiling N (W99.Fixed.ceiling a X 512 low)
  let candidates := SevenFixed.Packing.branchPrimes a X low H
  (low :: ((candidates.flatMap (fun p => [p,p+1])) ++ [H])).find? ok

theorem choose_ok {a N U : Nat} {X : List Nat} (hc : choose a X N = some U) :
    SevenFixedStrong.sharpOk (anchor := a) X U (16*U) = true :=
  List.find?_some (p := fun u => SevenFixedStrong.sharpOk (anchor := a) X u (16*u)) hc

def raw (a : Nat) (X : List Nat) (N U : Nat) : List Nat :=
  rangeCandidates (X.any seedResidues) (opens (anchor := a) X) (succProd X) N U

def skip (X : List Nat) (N p : Nat) : Bool :=
  fastSkip (X.filter (fun q => decide (N ≤ q))) (succProd X) X.prod p

def live (a : Nat) (X : List Nat) (N U : Nat) : List Nat :=
  (raw a X N U).filter (fun p => !(skip X N p))

/-- One pass through the retained candidates, with no certificate allocation or branch search. -/
def direct (a : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, X, N =>
    match choose a X N with
    | none => false
    | some U => N == U || (live a X N U).all (fun p => direct a f (p::X) (p+1))

/-- An ordinary W43 certificate, needed only in the generic soundness argument. -/
def certificate (a : Nat) : Nat → List Nat → Nat → SharpCert
  | 0, _, _ => .cut
  | f+1, X, N =>
    match choose a X N with
    | none => .cut
    | some U => .node U (16*U) ((live a X N U).map fun p =>
      (p,certificate a f (p::X) (p+1)))

theorem transfers (a f : Nat) : ∀ (X : List Nat) (N : Nat), direct a f X N = true →
    SevenFixedStrong.sharpCheck (anchor := a) [] f X N (certificate a f X N) = true := by
  induction f with
  | zero => intro X N hv; simp [direct] at hv
  | succ f ih =>
    intro X N hv
    cases hc : choose a X N with
    | none => simp [direct,hc] at hv
    | some U =>
      simp only [direct,hc,Bool.or_eq_true,beq_iff_eq] at hv
      rw [certificate,hc]
      simp only [SevenFixedStrong.sharpCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨choose_ok hc, ?_⟩
      rcases hv with hnu | hchildren
      · exact Or.inl hnu
      · right
        constructor
        · apply List.all_eq_true.mpr
          intro p hp
          by_cases hskip : skip X N p = true
          · exact Bool.or_eq_true_iff.mpr (Or.inl hskip)
          · apply Bool.or_eq_true_iff.mpr; right
            apply List.any_eq_true.mpr
            refine ⟨(p, certificate a f (p::X) (p+1)), ?_, by simp⟩
            apply List.mem_map.mpr
            refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
            cases he : skip X N p with
            | false => rfl
            | true => exact False.elim (hskip he)
        · apply List.all_eq_true.mpr
          intro b hb
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
          exact ih (p::X) (p+1) (List.all_eq_true.mp hchildren p hp)
end W99.FixedDirect
