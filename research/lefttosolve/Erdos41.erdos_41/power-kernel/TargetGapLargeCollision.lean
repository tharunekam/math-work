module
prelude
public import TargetGapRender
public import TargetGapLargeBalanced

@[expose] public section
namespace Erdos41.TargetGapLargeCollision
open TargetGapWalk TargetGapSides TargetGapCertificate TargetGapPaths
open ThreeHalvesZero

/-- A disjoint same-cardinality rounded collision at order four with
top exponent at least 48 is impossible when all exponents are ≥14. -/
theorem excludes (cert : Certified ⟨4*2^48,3^48,some 4⟩ ⟨7,0,1,1,0,true⟩)
    (F : Nat) (xs ys : List Nat) (old : 48≤F) (topL : F∈xs)
    (rx : ∀e∈xs,14≤e ∧ e≤F) (ry : ∀e∈ys,14≤e ∧ e≤F)
    (dis : ∀e∈xs,e∉ys) (lx : xs.length≤4) (bal : xs.length=ys.length)
    (eq : (xs.map floorValue).sum=(ys.map floorValue).sum) : False := by
  obtain ⟨ts,cap,ord,pos,neg⟩:=TargetGapRender.render F xs ys topL
    (fun e he=>(rx e he).2) (fun e he=>(ry e he).2)
  let full : List Step:=⟨0,true⟩::ts
  have readL (u : Step) (hu : u∈full) (b : u.plus=true) : F-u.gap∈xs :=
    pos.mem_iff.mp ((side_mem F true full _).mpr ⟨u,hu,b,rfl⟩)
  have readR (u : Step) (hu : u∈full) (b : u.plus=false) : F-u.gap∈ys :=
    neg.mem_iff.mp ((side_mem F false full _).mpr ⟨u,hu,b,rfl⟩)
  have col : SameGap full := by
    intro u hu v hv same
    cases bu : u.plus <;> cases bv : v.plus
    · rfl
    · exact False.elim (dis _ (readL v hv bv) (same ▸ readR u hu bu))
    · exact False.elim (dis _ (readL u hu bu) (same.symm ▸ readR v hv bv))
    · rfl
  have range (u : Step) (hu : u∈full) : u.gap≤F ∧ 14≤F-u.gap := by
    refine ⟨cap u hu,?_⟩
    cases b : u.plus with
    | true => exact (rx _ (readL u hu b)).1
    | false => exact (ry _ (readR u hu b)).1
  have pn : count true full=xs.length := (side_count F true full).symm.trans pos.length_eq
  have nn : count false full=ys.length := (side_count F false full).symm.trans neg.length_eq
  have big:=TargetGapLargeBalanced.separates cert F ts old range ord col
    (pn.trans (bal.trans nn.symm)) (Nat.le_trans (Nat.le_of_eq pn) lx)
  have l : mass F true full=(xs.map (w F)).sum :=
    (side_mass F true full cap).symm.trans ((pos.map (w F)).sum_nat)
  have r : mass F false full=(ys.map (w F)).sum :=
    (side_mass F false full cap).symm.trans ((neg.map (w F)).sum_nat)
  change 4*2^F≤(raw F full).natAbs at big
  simp only [raw,l,r] at big
  have sm:=TargetGapFloorBounds.raw_small 4 F (by decide) xs ys lx (bal ▸ lx)
    (fun e he=>(rx e he).2) (fun e he=>(ry e he).2) eq
  omega

end Erdos41.TargetGapLargeCollision
#print axioms Erdos41.TargetGapLargeCollision.excludes
