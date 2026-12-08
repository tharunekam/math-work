module
public import CyclicShadowNecessity
import all CyclicShadowNecessity

public section
namespace E19CyclicShadow

/-- Try the partner of the first remaining vertex and recurse after erasing the pair. -/
def canMatch {V : Type} [DecidableEq V] (edge : V → V → Bool) : Nat → List V → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n+1, x :: xs => xs.any fun y => edge x y && canMatch edge n (xs.erase y)

/-- Any fixed-point-free involution whose pairs are edges is found by this search. -/
theorem canMatch_of_mate {V : Type} [DecidableEq V] (edge : V → V → Bool)
    (f : V → V) (square : ∀ x, f (f x) = x) (n : Nat) (vs : List V)
    (nd : vs.Nodup) (size : vs.length ≤ n)
    (good : ∀ x ∈ vs, f x ∈ vs ∧ f x ≠ x ∧ edge x (f x) = true) :
    canMatch edge n vs = true := by
  induction n generalizing vs with
  | zero =>
    cases vs with
    | nil => rfl
    | cons x xs => simp at size
  | succ n ih =>
    cases vs with
    | nil => rfl
    | cons x xs =>
      have hd := List.nodup_cons.mp nd
      have first := good x (List.mem_cons_self ..)
      have fy : f x ∈ xs := (List.mem_cons.mp first.1).resolve_left first.2.1
      simp only [canMatch, List.any_eq_true, Bool.and_eq_true]
      refine ⟨f x, fy, first.2.2, ih _ (hd.2.erase _) ?_ ?_⟩
      · rw [List.length_erase_of_mem fy]
        simp only [List.length_cons] at size
        omega
      · intro z hz
        obtain ⟨notPartner,old⟩ := hd.2.mem_erase_iff.mp hz
        have zne : z ≠ x := by
          intro eq
          exact hd.1 (eq ▸ old)
        have chk := good z (List.mem_cons_of_mem _ old)
        have fxne : f z ≠ x := by
          intro eq
          exact notPartner ((square z).symm.trans (congrArg f eq))
        have fjne : f z ≠ f x := by
          intro eq
          exact zne ((square z).symm.trans ((congrArg f eq).trans (square x)))
        exact ⟨hd.2.mem_erase_iff.mpr ⟨fjne,(List.mem_cons.mp chk.1).resolve_left fxne⟩,
               chk.2⟩

def supported : List (Fin 13) := (List.finRange 12).map Fin.castSucc

def coOccurs (masks : List Nat) (x y : Fin 13) : Bool :=
  masks.any (fun m => m.testBit x.val && m.testBit y.val)

private theorem support_spec : ∀ x : Fin 13, x ∈ supported ↔ x ≠ Fin.last 12 := by decide +kernel

/-- Failure of the executable test excludes any normalized cyclic twelve-coloring. -/
theorem no_cyclic_of_search (masks : List Nat)
    (failed : canMatch (coOccurs masks) 12 supported = false) :
    ¬ ∃ label decode : Fin 13 → Fin 13,
      (∀ x, decode (label x) = x) ∧ (∀ c, label (decode c) = c) ∧
      label (Fin.last 12) = 0 ∧
      ∀ x y, x ≠ y → coOccurs masks x y = false → label x + label y ≠ 0 := by
  rintro ⟨label,decode,linv,rinv,normalize,ordinary⟩
  let sites (i : { m // m ∈ masks }) (v : Fin 13) : Prop := i.val.testBit v.val = true
  have pair (x y : Fin 13) : (∃ b, sites b x ∧ sites b y) ↔ coOccurs masks x y = true := by
    simp only [coOccurs, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨b,hx,hy⟩
      exact ⟨b.val,b.property,hx,hy⟩
    · rintro ⟨m,hm,hx,hy⟩
      exact ⟨⟨m,hm⟩,hx,hy⟩
  obtain ⟨mate,_,square,cover⟩ := matching_of_cyclic sites label decode linv rinv _ normalize
    (fun x y hxy h => ordinary x y hxy (Bool.eq_false_iff.mpr fun h' => h ((pair x y).mpr h')))
  have nd : supported.Nodup := by decide +kernel
  have len : supported.length ≤ 12 := by decide +kernel
  have found := canMatch_of_mate (coOccurs masks) mate square 12 supported nd len (by
    intro x hx
    have h := cover x ((support_spec x).mp hx)
    exact ⟨(support_spec _).mpr h.1,h.2.1,(pair _ _).mp h.2.2⟩)
  rw [failed] at found
  contradiction

#print axioms canMatch_of_mate
#print axioms no_cyclic_of_search
end E19CyclicShadow
