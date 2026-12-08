module
public import ColoredGaps
public import EndpointScale

@[expose] public section
namespace Erdos1191.FiniteRuler
open Finset EndpointTriangle EndpointScale

/-- Restrict the code to pairs whose two original marks both lie in E. -/
def restrict (b : ℕ → ℕ) (E : Finset ℕ) (d : ℕ) := if b d∈E ∧ b d+d∈E then b d else 0

theorem consistent (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) : Consistent (restrict b E) := by
  let χ (x : ℕ) := decide (x∈E)
  have same : restrict b E=ColoredGaps.subcode b χ true := by
    funext d
    simp [restrict,ColoredGaps.subcode,χ]
  rw [same]
  exact ColoredGaps.consistent b h χ true

theorem positive_cell {b : ℕ → ℕ} {E : Finset ℕ} {d} (live : 0<restrict b E d) :
    restrict b E d=b d ∧ b d∈E ∧ b d+d∈E := by
  by_cases joined : b d∈E ∧ b d+d∈E
  · exact ⟨if_pos joined,joined⟩
  · simp [restrict,joined] at live

private theorem pos {b : ℕ → ℕ} {x} (hx : Mark b x) : 0<x := by
  obtain ⟨i,ip,bp,hi|hi⟩ := hx <;> omega

/-- With at least two distinct genuine input marks, the finite restriction
has exactly the prescribed marks, even at the extreme endpoints. -/
theorem marks (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ)
    (all : ∀ x∈E,Mark b x) (size : 1<E.card) (x : ℕ) : Mark (restrict b E) x ↔ x∈E := by
  constructor
  · rintro ⟨d,_,live,xe⟩
    obtain ⟨eq,low,high⟩ := positive_cell live
    rw [eq] at xe
    rcases xe with e|e <;> rwa [e]
  · intro member
    obtain ⟨y,ym,ne⟩ := exists_mem_ne size x
    have re (x y : ℕ) (ex : x∈E) (ey : y∈E) (xy : x<y) : restrict b E (y-x)=x := by
      obtain ⟨i,ip,ib,ix⟩ := all x ex
      obtain ⟨j,jp,jb,jy⟩ := all y ey
      have eq := h i j x y ip jp ib jb ix jy xy
      simp [restrict,eq,ex,ey,show x+(y-x)=y by omega]
    rcases lt_or_gt_of_ne ne with yx|xy
    · have eq := re y x ym member yx
      exact ⟨x-y,by omega,(by rw [eq];exact pos (all y ym)),Or.inr (by rw [eq];omega)⟩
    · have eq := re x y member ym xy
      exact ⟨y-x,by omega,(by rw [eq];exact pos (all x member)),Or.inl eq.symm⟩

theorem preserve_count (b : ℕ → ℕ) (h : Consistent b) {a j : ℕ} (le : j≤a) (size : 1<count b a) :
    count (restrict b (markPrefix b (4^a))) j=count b j := by
  let E := markPrefix b (4^a)
  have eq (x) := marks b h E (fun y hy => (in_prefix.mp hy).2) size x
  have same : markPrefix (restrict b E) (4^j)=markPrefix b (4^j) := by
    ext x
    rw [in_prefix,in_prefix,eq]
    constructor
    · rintro ⟨range,member⟩
      exact ⟨range,(in_prefix.mp member).2⟩
    · rintro ⟨⟨xp,bound⟩,xm⟩
      exact ⟨⟨xp,bound⟩,in_prefix.mpr ⟨⟨xp,bound.trans (Nat.pow_le_pow_right (by decide) le)⟩,xm⟩⟩
  exact congrArg card same

end Erdos1191.FiniteRuler
#print axioms Erdos1191.FiniteRuler.consistent
#print axioms Erdos1191.FiniteRuler.marks
#print axioms Erdos1191.FiniteRuler.preserve_count
