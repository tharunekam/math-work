import IndexedImage

namespace CapDP.DirectImage

open CapDP.RowMachine CapDP.SymbolicImage CapDP.IndexedImage

def check (child : Children) : List RowSpec → Nat → Nat → S → Bool
  | [], a, b, s => decide (a ≠ 1 ∨ s ≠ 0 ∨ b = 1)
  | row::rs, a, b, s =>
    if a = 0 then true else
      (List.finRange 4).all fun i =>
        if child a i = 0 then true else
          (alternatives row.flush s).all fun choice =>
            if Allowed row i choice.1 then
              check child rs (child a i) (child b (destDigit i choice.1)) choice.2
            else true

theorem sound (child : Children) (dead : ∀ i, child 0 i = 0)
    {rows : List RowSpec} {s : S} {ins outs : List PairDigit} {digits : List Digit}
    (trajectory : ImagePath rows s ins digits outs) {src dst : Nat}
    (cert : check child rows src dst s = true) (reads : Reads child src ins) :
    Reads child dst outs := by
  induction trajectory generalizing src dst with
  | done =>
    change src = 1 at reads
    change dst = 1
    have h : src ≠ 1 ∨ (0 : S) ≠ 0 ∨ dst = 1 := of_decide_eq_true cert
    rcases h with h | h | h
    · exact (h reads).elim
    · exact (h rfl).elim
    · exact h
  | @step row rs s t i g is gs os allow physical rest ih =>
    by_cases empty : src = 0
    · subst src
      exact (dead_rejects child dead _ reads).elim
    change Reads child (child src i) is at reads
    by_cases absent : child src i = 0
    · rw [absent] at reads
      exact (dead_rejects child dead _ reads).elim
    simp only [check, if_neg empty] at cert
    have byDigit := List.all_eq_true.mp cert i (List.mem_finRange i)
    simp only [if_neg absent] at byDigit
    have pieceCheck := List.all_eq_true.mp byDigit (g,t) (includes_nfa row.flush s t g physical)
    simp only [if_pos allow] at pieceCheck
    exact ih pieceCheck reads

theorem accepted (child : Children) (dead : ∀ i, child 0 i = 0)
    (rows : List RowSpec) (src dst : Nat) (ins outs : List PairDigit) (digits : List Digit)
    (cert : check child rows src dst 0 = true) (readable : Reads child src ins)
    (labels : Labels rows ins digits outs) (acceptedWord : accept (word rows digits) = true) :
    Reads child dst outs := by
  have high := (accept_iff_geometric_path _).mp acceptedWord
  have geom := (physicalWalk_iff_evaluate ..).mpr high
  have path := (walk_iff_physical ..).mpr geom
  exact sound child dead ((image_characterization ..).mpr ⟨labels,path⟩) cert readable

end CapDP.DirectImage
