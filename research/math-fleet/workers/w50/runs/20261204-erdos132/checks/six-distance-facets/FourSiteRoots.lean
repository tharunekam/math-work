import LowerRootMasks

namespace Erdos132.LowerRootMasks

structure FourPage where
  start : Nat
  codes : List Nat

def fourValid (s : Stage) (raw record : Nat) : Bool :=
  let targetId := record%32
  let sites := (record >>> 5)%65536
  let hues := record >>> 21
  let t := s.target targetId
  decide (targetId<s.total) && Erdos132.PackedSubword.accepts 4 s.k 4 t.1
    (packed 8 (decoded s.k raw 6)) t.2 sites hues

def FourPage.valid (p : FourPage) (s : Stage) : Bool :=
  (List.range p.codes.length).all fun i => fourValid s (p.start+i) (p.codes[i]?.getD 0)

def FourPage.includes (p : FourPage) (raw : Nat) : Bool :=
  decide (p.start≤raw ∧ raw<p.start+p.codes.length)

/-- Every raw four-site labeling is taken to an actual certified representative. -/
theorem four_exhaustive (s : Stage) (pages : List FourPage)
    (valid : pages.all (fun p => p.valid s)=true)
    (cover : (List.range (s.k^6)).all (fun t => pages.any (fun p => p.includes t))=true)
    {raw : Nat} (hr : raw<s.k^6) : ∃ record,fourValid s raw record=true := by
  have which := List.all_eq_true.mp cover raw (List.mem_range.mpr hr)
  obtain ⟨p,hp,contains⟩ := List.any_eq_true.mp which
  have bounds := of_decide_eq_true contains
  have lower : p.start≤raw := bounds.1
  have upper : raw<p.start+p.codes.length := bounds.2
  have index : raw-p.start<p.codes.length := by omega
  have ok := List.all_eq_true.mp (List.all_eq_true.mp valid p hp)
    (raw-p.start) (List.mem_range.mpr index)
  have sum : p.start+(raw-p.start)=raw := by omega
  exact ⟨_,by simpa only [sum] using ok⟩

end Erdos132.LowerRootMasks
#print axioms Erdos132.LowerRootMasks.four_exhaustive
