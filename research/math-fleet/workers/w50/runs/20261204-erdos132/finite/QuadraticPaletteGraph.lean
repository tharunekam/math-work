import SixTerminalColours

namespace Erdos132.QuadraticPaletteGraph
open Erdos132.SixTerminalColours

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

universe uI
variable {ι : Type uI} (edge : ι → ι → Bool)

abbrev Adjacent (r : Bool) (u v : ι) : Prop := u=v ∨ edge u v=r

def Triangle (r : Bool) (a b c : ι) : Prop :=
  a≠b ∧ a≠c ∧ b≠c ∧ edge a b=r ∧ edge a c=r ∧ edge b c=r

/-- Two monochromatic triangles with a common edge contain no edge
of the other colour among their four vertices. -/
def Diamond : Prop := ∀ r a b u v, a≠b → edge a b=r →
  Adjacent edge r a u → Adjacent edge r b u →
  Adjacent edge r a v → Adjacent edge r b v → Adjacent edge r u v

def PairHits (r : Bool) (a b : ι) : Prop :=
  ∀ y, Adjacent edge r a y ∨ Adjacent edge r b y

def Ends : Prop := ∀ r a b c, Triangle edge r a b c →
  PairHits edge r a b ∨ PairHits edge r a c ∨ PairHits edge r b c

private theorem hits (ends : Ends edge) (r : Bool) {a b c : ι} (tri : Triangle edge r a b c)
    (y : ι) : Adjacent edge r a y ∨ Adjacent edge r b y ∨ Adjacent edge r c y := by
  rcases ends r a b c tri with p|p|p <;> have h := p y <;> grind

/-- Four mutually adjacent sites force the entire graph to have their colour. -/
theorem four_force (sym : ∀ u v, edge u v=edge v u) (ends : Ends edge)
    (diamond : Diamond edge) (r : Bool) {a b c d : ι}
    (tri : Triangle edge r a b c) (ad : a≠d) (bd : b≠d) (cd : c≠d)
    (ead : edge a d=r) (ebd : edge b d=r) (ecd : edge c d=r) :
    ∀ u v, u≠v → edge u v=r := by
  obtain ⟨ab,ac,bc,eab,eac,ebc⟩ := tri
  have both (y : ι) : Adjacent edge r a y ∧ Adjacent edge r b y := by
    have abc := hits edge ends r (a:=a) (b:=b) (c:=c) ⟨ab,ac,bc,eab,eac,ebc⟩ y
    have abd := hits edge ends r (a:=a) (b:=b) (c:=d) ⟨ab,ad,bd,eab,ead,ebd⟩ y
    have acd := hits edge ends r (a:=a) (b:=c) (c:=d) ⟨ac,ad,cd,eac,ead,ecd⟩ y
    have bcd := hits edge ends r (a:=b) (b:=c) (c:=d) ⟨bc,bd,cd,ebc,ebd,ecd⟩ y
    have ac_b := diamond r a c b y ac eac (Or.inr eab) (Or.inr ((sym c b).trans ebc))
    have ad_b := diamond r a d b y ad ead (Or.inr eab) (Or.inr ((sym d b).trans ebd))
    have bc_a := diamond r b c a y bc ebc (Or.inr ((sym b a).trans eab))
      (Or.inr ((sym c a).trans eac))
    have bd_a := diamond r b d a y bd ebd (Or.inr ((sym b a).trans eab))
      (Or.inr ((sym d a).trans ead))
    have cd_a := diamond r c d a y cd ecd (Or.inr ((sym c a).trans eac))
      (Or.inr ((sym d a).trans ead))
    have cd_b := diamond r c d b y cd ecd (Or.inr ((sym c b).trans ebc))
      (Or.inr ((sym d b).trans ebd))
    grind
  intro u v uv
  exact (diamond r a b u v ab eab (both u).1 (both u).2 (both v).1 (both v).2).resolve_left uv

private theorem extend (sym : ∀ u v, edge u v=edge v u) (ends : Ends edge)
    (diamond : Diamond edge) (r : Bool)
    (other : ∃ u v, u≠v ∧ edge u v≠r) {a b c : ι} (tri : Triangle edge r a b c)
    (pair : PairHits edge r a b) {y : ι} (ay : a≠y) (by' : b≠y) (cy : c≠y) :
    edge c y≠r := by
  intro ecy
  obtain ⟨ab,ac,bc,eab,eac,ebc⟩ := tri
  have old : Triangle edge r a b c := ⟨ab,ac,bc,eab,eac,ebc⟩
  rcases pair y with hit|hit
  · have eay := hit.resolve_left ay
    have eby := (diamond r a c b y ac eac (Or.inr eab) (Or.inr ((sym c b).trans ebc))
      (Or.inr eay) (Or.inr ecy)).resolve_left by'
    obtain ⟨u,v,uv,diff⟩ := other
    exact diff (four_force edge sym ends diamond r old ay by' cy eay eby ecy u v uv)
  · have eby := hit.resolve_left by'
    have eay := (diamond r b c a y bc ebc (Or.inr ((sym b a).trans eab))
      (Or.inr ((sym c a).trans eac)) (Or.inr eby) (Or.inr ecy)).resolve_left ay
    obtain ⟨u,v,uv,diff⟩ := other
    exact diff (four_force edge sym ends diamond r old ay by' cy eay eby ecy u v uv)

/-- A two-colouring with endpoint hits and monochromatic diamond closure has at most five sites. -/
theorem impossible_of_six (sym : ∀ u v, edge u v=edge v u) (ends : Ends edge)
    (diamond : Diamond edge) (other : ∀ r, ∃ u v, u≠v ∧ edge u v≠r)
    (six : Fin 6 → ι) (inj : ∀ {i j}, six i=six j → i=j) : False := by
  let e : Colouring := fun i j => edge (six i) (six j)
  have lift {r a b c} (t : Mono e r a b c) : Triangle edge r (six a) (six b) (six c) := by
    obtain ⟨ab,ac,bc,eab,eac,ebc⟩ := t
    exact ⟨fun h => ab (inj h),fun h => ac (inj h),fun h => bc (inj h),eab,eac,ebc⟩
  have dom : Dominates e := by
    intro r a b c t y hy
    obtain ⟨ya,yb,yc⟩ := hy
    rcases hits edge ends r (lift t) (six y) with h|h|h
    · exact Or.inl ((sym _ _).trans (h.resolve_left (fun z => ya (inj z.symm))))
    · exact Or.inr (Or.inl ((sym _ _).trans (h.resolve_left (fun z => yb (inj z.symm)))))
    · exact Or.inr (Or.inr ((sym _ _).trans (h.resolve_left (fun z => yc (inj z.symm)))))
  have mid : HasMiddle e := by
    intro r a b c t
    have original := lift t
    obtain ⟨ab,ac,bc,eab,eac,ebc⟩ := original
    rcases ends r _ _ _ ⟨ab,ac,bc,eab,eac,ebc⟩ with h|h|h
    · refine Or.inr (Or.inr ?_)
      intro y hy
      obtain ⟨ya,yb,yc⟩ := hy
      exact extend edge sym ends diamond r (other r) ⟨ab,ac,bc,eab,eac,ebc⟩ h
        (fun z => ya (inj z.symm)) (fun z => yb (inj z.symm)) (fun z => yc (inj z.symm))
    · refine Or.inr (Or.inl ?_)
      intro y hy
      obtain ⟨ya,yb,yc⟩ := hy
      exact extend edge sym ends diamond r (other r)
        ⟨ac,ab,Ne.symm bc,eac,eab,(sym _ _).trans ebc⟩ h
        (fun z => ya (inj z.symm)) (fun z => yc (inj z.symm)) (fun z => yb (inj z.symm))
    · refine Or.inl ?_
      intro y hy
      obtain ⟨ya,yb,yc⟩ := hy
      exact extend edge sym ends diamond r (other r)
        ⟨bc,Ne.symm ab,Ne.symm ac,ebc,(sym _ _).trans eab,(sym _ _).trans eac⟩ h
        (fun z => yb (inj z.symm)) (fun z => yc (inj z.symm)) (fun z => ya (inj z.symm))
  exact impossible e (fun i j => sym (six i) (six j)) dom mid

end Erdos132.QuadraticPaletteGraph

#print axioms Erdos132.QuadraticPaletteGraph.four_force
#print axioms Erdos132.QuadraticPaletteGraph.impossible_of_six
