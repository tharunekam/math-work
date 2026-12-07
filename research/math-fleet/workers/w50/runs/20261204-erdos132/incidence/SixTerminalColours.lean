module
prelude
public import Init
public section
namespace Erdos132.SixTerminalColours

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

abbrev Site := Fin 6
abbrev Colouring := Site → Site → Bool

def Away (x a b c : Site) : Prop := x≠a ∧ x≠b ∧ x≠c
def Mono (e : Colouring) (r : Bool) (a b c : Site) : Prop :=
  a≠b ∧ a≠c ∧ b≠c ∧ e a b=r ∧ e a c=r ∧ e b c=r

def Dominates (e : Colouring) : Prop := ∀ r a b c, Mono e r a b c →
  ∀ x, Away x a b c → e x a=r ∨ e x b=r ∨ e x c=r

def Unused (e : Colouring) (r : Bool) (m a b c : Site) : Prop :=
  ∀ x, Away x a b c → e m x≠r

def HasMiddle (e : Colouring) : Prop := ∀ r a b c, Mono e r a b c →
  Unused e r a a b c ∨ Unused e r b a b c ∨ Unused e r c a b c

private theorem opposite {a b : Bool} (h : a≠b) : a= !b := by
  cases a <;> cases b <;> simp_all

private theorem five :
  ∀ a b c d e : Bool,
  (a=b ∧ a=c) ∨ (a=b ∧ a=d) ∨ (a=b ∧ a=e) ∨
  (a=c ∧ a=d) ∨ (a=c ∧ a=e) ∨ (a=d ∧ a=e) ∨
  (b=c ∧ b=d) ∨ (b=c ∧ b=e) ∨ (b=d ∧ b=e) ∨ (c=d ∧ c=e) := by decide

private theorem star (e : Colouring) : ∃ i j k : Site,
    [0,i,j,k].Nodup ∧ e 0 i=e 0 j ∧ e 0 i=e 0 k := by
  rcases five (e 0 1) (e 0 2) (e 0 3) (e 0 4) (e 0 5) with
    h|h|h|h|h|h|h|h|h|h
  · exact ⟨1,2,3,by decide,h⟩
  · exact ⟨1,2,4,by decide,h⟩
  · exact ⟨1,2,5,by decide,h⟩
  · exact ⟨1,3,4,by decide,h⟩
  · exact ⟨1,3,5,by decide,h⟩
  · exact ⟨1,4,5,by decide,h⟩
  · exact ⟨2,3,4,by decide,h⟩
  · exact ⟨2,3,5,by decide,h⟩
  · exact ⟨2,4,5,by decide,h⟩
  · exact ⟨3,4,5,by decide,h⟩

theorem ramsey (e : Colouring) : ∃ r a b c, Mono e r a b c := by
  obtain ⟨i,j,k,distinct,hj,hk⟩ := star e
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_true,or_false,not_or] at distinct
  let r := e 0 i
  by_cases ij : e i j=r
  · exact ⟨r,0,i,j,by unfold Mono; grind⟩
  by_cases ik : e i k=r
  · exact ⟨r,0,i,k,by unfold Mono; grind⟩
  by_cases jk : e j k=r
  · exact ⟨r,0,j,k,by unfold Mono; grind⟩
  exact ⟨!r,i,j,k,by unfold Mono; have := opposite ij; have := opposite ik; have := opposite jk; grind⟩

private theorem complete : ∀ a b c : Site, a≠b → a≠c → b≠c →
    ∃ x y z : Site, [a,b,c,x,y,z].Nodup := by decide

private theorem cross :
    ∀ r ax ay bx by' : Bool,
      (ax=r ∨ bx=r) → (ay=r ∨ by'=r) →
      (ax= !r ∨ ay= !r) → (bx= !r ∨ by'= !r) →
      (ax= !r ∨ bx= !r) ∧ (ay= !r ∨ by'= !r) := by decide

private theorem framed {e : Colouring} (sym : ∀ i j, e i j=e j i)
    (dom : Dominates e) (middle : HasMiddle e)
    {r a b c} (base : Mono e r a b c) (unused : Unused e r c a b c) : False := by
  obtain ⟨ab,ac,bc,eab,eac,ebc⟩ := base
  have base' : Mono e r a b c := ⟨ab,ac,bc,eab,eac,ebc⟩
  obtain ⟨x,y,z,nd⟩ := complete a b c ab ac bc
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_true,or_false,not_or] at nd
  have redOutside {u v w : Site} (hu : Away u a b c) (hv : Away v a b c)
      (hw : Away w a b c) (uv : u≠v) (uw : u≠w) (vw : v≠w) : e u v=r := by
    apply Classical.byContradiction
    intro un
    have cut := opposite un
    have cu := opposite (unused u hu)
    have cv := opposite (unused v hv)
    have cw := opposite (unused w hw)
    have blue : Mono e (!r) c u v := by
      rcases hu with ⟨_,_,h⟩
      rcases hv with ⟨_,_,j⟩
      exact ⟨Ne.symm h,Ne.symm j,uv,cu,cv,cut⟩
    have ra := dom (!r) c u v blue a (by unfold Away at *; grind)
    have rb := dom (!r) c u v blue b (by unfold Away at *; grind)
    have rx := dom r a b c base' u hu
    have ry := dom r a b c base' v hv
    have abits := cross r (e a u) (e a v) (e b u) (e b v)
    have h₁ : e a u=r ∨ e b u=r := by
      rw [sym u a,sym u b,sym u c] at rx
      grind
    have h₂ : e a v=r ∨ e b v=r := by
      rw [sym v a,sym v b,sym v c] at ry
      grind
    have h₃ : e a u= !r ∨ e a v= !r := by grind
    have h₄ : e b u= !r ∨ e b v= !r := by grind
    obtain ⟨atU,atV⟩ := abits h₁ h₂ h₃ h₄
    rcases middle (!r) c u v blue with m|m|m
    · exact m w (by unfold Away at *; grind) cw
    · rcases atU with h|h
      · exact m a (by unfold Away at *; grind) ((sym u a).trans h)
      · exact m b (by unfold Away at *; grind) ((sym u b).trans h)
    · rcases atV with h|h
      · exact m a (by unfold Away at *; grind) ((sym v a).trans h)
      · exact m b (by unfold Away at *; grind) ((sym v b).trans h)
  have hx : Away x a b c := by unfold Away; grind
  have hy : Away y a b c := by unfold Away; grind
  have hz : Away z a b c := by unfold Away; grind
  have out : Mono e r x y z :=
    ⟨by grind,by grind,by grind,
      redOutside hx hy hz (by grind) (by grind) (by grind),
      redOutside hx hz hy (by grind) (by grind) (by grind),
      redOutside hy hz hx (by grind) (by grind) (by grind)⟩
  rcases dom r x y z out c (by unfold Away at *; grind) with h|h|h
  · exact unused x hx h
  · exact unused y hy h
  · exact unused z hz h

/-- Some monochromatic triangle either misses an outside site in its own colour,
or each of its three vertices has an outside neighbour of that colour. -/
theorem impossible (e : Colouring) (sym : ∀ i j, e i j=e j i)
    (dom : Dominates e) (middle : HasMiddle e) : False := by
  obtain ⟨r,a,b,c,h⟩ := ramsey e
  obtain ⟨ab,ac,bc,x,y,z⟩ := h
  have orig : Mono e r a b c := ⟨ab,ac,bc,x,y,z⟩
  rcases middle r a b c orig with m|m|m
  · have perm : Mono e r b c a := ⟨bc,Ne.symm ab,Ne.symm ac,z,(sym b a).trans x,(sym c a).trans y⟩
    exact framed sym dom middle perm (fun p hp => m p (by unfold Away at *; grind))
  · have perm : Mono e r a c b := ⟨ac,ab,Ne.symm bc,y,x,(sym c b).trans z⟩
    exact framed sym dom middle perm (fun p hp => m p (by unfold Away at *; grind))
  · exact framed sym dom middle orig m

end Erdos132.SixTerminalColours
#print axioms Erdos132.SixTerminalColours.ramsey
#print axioms Erdos132.SixTerminalColours.impossible
