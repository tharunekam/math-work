import CachedMask

namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

/-- Update the occupied and available bits during one forward traversal. -/
def maskLoop (uMask aMask : R → Nat) : List R → Nat → Nat → Bool
  | [], seen, allowed => decide (seen &&& allowed = seen)
  | p::ps, seen, allowed =>
    decide (p.1 < 165 ∧ seen &&& uMask p = 0) &&
      maskLoop uMask aMask ps (seen ||| uMask p) (allowed ||| aMask p)

theorem maskLoop_sound (uMask aMask : R → Nat) (xs : List R) (seen allowed : Nat)
    (h : maskLoop uMask aMask xs seen allowed = true) :
    (∀ p ∈ xs, p.1 < 165) ∧ (scan uMask xs).2 = true ∧
    seen &&& unionWith uMask xs = 0 ∧
    (seen ||| unionWith uMask xs) &&& (allowed ||| unionWith aMask xs) = seen ||| unionWith uMask xs := by
  induction xs generalizing seen allowed with
  | nil => simpa [maskLoop, scan, unionWith] using h
  | cons p ps ih =>
    simp only [maskLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi,sep⟩,tail⟩ := h
    obtain ⟨valid,apart,hExt,cover⟩ := ih _ _ tail
    rw [Nat.and_or_distrib_right] at hExt
    obtain ⟨noSeen,noHead⟩ := Nat.or_eq_zero_iff.mp hExt
    refine ⟨?_,?_,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with eq | mem
      · simpa only [eq] using hi
      · exact valid q mem
    · change ((scan uMask ps).2 && decide (uMask p &&& (scan uMask ps).1 = 0)) = true
      rw [apart, scan_union]
      simp [noHead]
    · change seen &&& (uMask p ||| unionWith uMask ps) = 0
      rw [Nat.and_or_distrib_left,sep,noSeen,Nat.zero_or]
    · simpa only [unionWith,Nat.or_assoc] using cover

def streamOK (base table : Array Nat) (diag : Nat) (s cs : List Nat) : Bool :=
  maskLoop (fun p => (base[p.1]?.getD 0) <<< (11*p.2.val))
    (fun p => table[p.1]?.getD 0) (rawRows s cs) 0 diag

theorem streamOK_implies (base table : Array Nat) (diag : Nat) (s cs : List Nat)
    (h : streamOK base table diag s cs = true) : cachedOK base table diag s cs = true := by
  let f := fun p : R => (base[p.1]?.getD 0) <<< (11*p.2.val)
  let e := fun p : R => table[p.1]?.getD 0
  obtain ⟨valid,apart,_,cover⟩ := maskLoop_sound f e (rawRows s cs) 0 diag h
  simp only [cachedOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  exact ⟨valid,apart,by simpa only [scan_union,Nat.zero_or,f,e] using cover⟩

theorem streamOK_sound (base table : Array Nat) (diag : Nat) (s labels cs : List Nat)
    (hu : useTableOK base = true) (he : edgeTableOK labels table = true)
    (hd : diag = selfMask labels) (ho : orderOK labels = true)
    (hc : streamOK base table diag s cs = true) : hasPalette (decodeState s) :=
  cachedOK_sound _ _ _ _ _ _ hu he hd ho (streamOK_implies _ _ _ _ _ hc)

#print axioms streamOK_sound
end EFL11.MaskPalette
