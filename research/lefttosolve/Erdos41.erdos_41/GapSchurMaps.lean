module
prelude
public import FiniteGapAlignment
public import InfiniteGapInclusion

@[expose] public section
namespace Erdos41.GapSchurMaps
open LocalGapIntervals

/-- A map of positive gap labels preserving each addition which already
occurs among those labels. Its value at zero is free to normalize. -/
structure Maps (P Q : Nat → Prop) (F : Nat → Nat) : Prop where
  zero : F 0=0
  positive : ∀ d, Gap P d → Gap Q (F d)
  add : ∀ u v, Gap P u → Gap P v → Gap P (u+v) → F (u+v)=F u+F v

private theorem arc {P : Nat → Prop} {x y : Nat} (hx : P x) (hy : P y)
    (lt : x<y) : Gap P (y-x) := ⟨x,y,hx,hy,lt,by omega⟩

private theorem from_zero {P : Nat → Prop} (p0 : P 0) {x : Nat} (px : P x)
    (lt : 0<x) : Gap P x := ⟨0,x,p0,px,lt,by omega⟩

theorem difference {P Q : Nat → Prop} {F : Nat → Nat}
    (h : Maps P Q F) (p0 : P 0) {x y : Nat} (px : P x) (py : P y) (lt : x<y) :
    F y=F x+F (y-x) := by
  by_cases x0 : x=0
  · subst x
    simp [h.zero]
  · have gx := from_zero p0 px (by omega)
    have gy := from_zero p0 py (by omega)
    have eq : x+(y-x)=y := by omega
    have gy' : Gap P (x+(y-x)) := eq.symm ▸ gy
    have s := h.add x (y-x) gx (arc px py lt) gy'
    rw [eq] at s
    exact s

theorem increasing {P Q : Nat → Prop} {F : Nat → Nat}
    (h : Maps P Q F) (p0 : P 0) {x y : Nat} (px : P x) (py : P y)
    (lt : x<y) : F x<F y := by
  obtain ⟨a,b,_,_,hab,eq⟩ := h.positive _ (arc px py lt)
  have s := difference h p0 px py lt
  omega

def Image (F : Nat → Nat) (P : Nat → Prop) (u : Nat) : Prop :=
  ∃ x, P x ∧ F x=u

theorem image_gaps {P Q : Nat → Prop} {F : Nat → Nat}
    (h : Maps P Q F) (p0 : P 0) (d : Nat) (gap : Gap (Image F P) d) : Gap Q d := by
  obtain ⟨u,v,⟨x,px,ex⟩,⟨y,py,ey⟩,uv,eq⟩ := gap
  have lt : x<y := by
    by_cases back : y<x
    · have bad := increasing h p0 py px back
      omega
    · by_cases same : x=y
      · subst x
        omega
      · omega
  have relation := difference h p0 px py lt
  have label : F (y-x)=d := by omega
  exact label ▸ h.positive _ (arc px py lt)

/-- Every Schur map on a bounded normalized row with at least three
vertices is the length map of a monotone or antitone embedding into Q. -/
theorem bounded_embedding {P Q : Nat → Prop} {F : Nat → Nat}
    (uniq : ListTripleBridge.Unique Q) (h : Maps P Q F)
    (p0 : P 0) {p T : Nat} (pp : P p) (pT : P T) (lp : 0<p) (pt : p<T)
    (bounded : ∀x,P x → x≤T) :
    ∃ b, (∀x,P x → Q (b+F x)) ∨ (∀x,P x → Q (b+(F T-F x))) := by
  obtain ⟨b,t,qb,qt,_,eq⟩ := h.positive _ (from_zero p0 pT (by omega))
  have qT : Q (b+F T) := eq.symm ▸ qt
  have cp : Image F P (F p) := ⟨p,pp,rfl⟩
  have cT : Image F P (F T) := ⟨T,pT,rfl⟩
  have c0 : Image F P 0 := ⟨0,p0,h.zero⟩
  have fp := increasing h p0 p0 pp lp
  rw [h.zero] at fp
  have ft := increasing h p0 pp pT pt
  have cap (u : Nat) (cu : Image F P u) : u≤F T := by
    obtain ⟨x,px,ex⟩ := cu
    by_cases same : x=T
    · subst x
      omega
    · have lt := increasing h p0 px pT (show x<T from by have bnd := bounded x px; omega)
      omega
  obtain forward|backward := FiniteGapAlignment.align uniq (image_gaps h p0)
    c0 cp cT fp ft cap qb qT
  · exact ⟨b,Or.inl (fun x px => forward _ ⟨x,px,rfl⟩)⟩
  · exact ⟨b,Or.inr (fun x px => backward _ ⟨x,px,rfl⟩)⟩

private theorem pos_iff (P : Nat → Prop) (d : Nat) :
    InfiniteGapInclusion.Positive P d ↔ Gap P d := by
  constructor
  · rintro ⟨positive,a,b,ha,hb,eq⟩
    exact ⟨b,a,hb,ha,by omega,by omega⟩
  · rintro ⟨a,b,ha,hb,ab,eq⟩
    exact ⟨by omega,b,a,hb,ha,by omega⟩

/-- For an infinite one-sided normalized row every Schur map is induced
by an increasing vertex embedding into the B₃ target. -/
theorem infinite_embedding {P Q : Nat → Prop} {F : Nat → Nat}
    (uniq : ListTripleBridge.Unique Q) (h : Maps P Q F)
    (p0 : P 0) (inf : InfiniteGapInclusion.Unbounded P) :
    ∃ b, ∀x,P x → Q (b+F x) := by
  have lift (n : Nat) : ∃ x,P x ∧ n≤F x := by
    induction n with
    | zero => exact ⟨0,p0,by omega⟩
    | succ n ih =>
      obtain ⟨x,px,nx⟩ := ih
      obtain ⟨y,xy,py⟩ := inf x
      have lt := increasing h p0 px py xy
      exact ⟨y,py,by omega⟩
  have ci : InfiniteGapInclusion.Unbounded (Image F P) := by
    intro n
    obtain ⟨x,px,large⟩ := lift (n+1)
    exact ⟨F x,by omega,x,px,rfl⟩
  have c0 : Image F P 0 := ⟨0,p0,h.zero⟩
  have inclusion (d : Nat) (mem : InfiniteGapInclusion.Positive (Image F P) d) :
      InfiniteGapInclusion.Positive Q d :=
    (pos_iff Q d).mpr (image_gaps h p0 d ((pos_iff _ d).mp mem))
  obtain ⟨b,embedding⟩ := InfiniteGapInclusion.translated_subset uniq c0 ci inclusion
  exact ⟨b,fun x px => embedding _ ⟨x,px,rfl⟩⟩

end Erdos41.GapSchurMaps
#print axioms Erdos41.GapSchurMaps.difference
#print axioms Erdos41.GapSchurMaps.increasing
#print axioms Erdos41.GapSchurMaps.image_gaps
#print axioms Erdos41.GapSchurMaps.bounded_embedding
#print axioms Erdos41.GapSchurMaps.infinite_embedding
