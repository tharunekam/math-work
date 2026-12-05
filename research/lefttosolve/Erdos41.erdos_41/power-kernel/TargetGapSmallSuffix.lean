module
prelude
public import TargetGapShift
public import TargetGapRootBounds

@[expose] public section
namespace Erdos41.TargetGapSmallSuffix
open TargetGapCertificate TargetGapWalk TargetGapPaths TargetGapSides TargetGapShift
open TargetGapSplit TargetGapRootBounds

private theorem ordered (d : Nat) (bias : Bool) (ts : List Step)
    (ord : ts.Pairwise (fun u v=>u.gap≤v.gap)) :
    (ts.map (move d bias)).Pairwise (fun u v=>u.gap≤v.gap) := by
  induction ts with
  | nil => simp
  | cons u us ih =>
    have h:=List.pairwise_cons.mp ord
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih h.2⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hv
    exact Nat.sub_le_sub_right (h.1 w hw) d

private theorem colors (d : Nat) (bias : Bool) (ts : List Step) (col : SameGap ts)
    (lower : ∀u∈ts,d≤u.gap) : SameGap (ts.map (move d bias)) := by
  intro u hu v hv same
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hv
  change x.gap-d=y.gap-d at same
  have dx:=lower x hx
  have dy:=lower y hy
  have eq:=col x hx y hy (by omega)
  change (x.plus==bias)=(y.plus==bias)
  rw [eq]

/-- Three or fewer signed atoms with top exponent at least 14 have
raw separation at least four denominator units. The atoms are written
as gaps from any larger ambient exponent F. -/
theorem separates (F : Nat) (v : Step) (vs : List Step) (len : vs.length≤2)
    (top : ∀u∈v::vs,u.gap≤F) (ord : (v::vs).Pairwise (fun a b=>a.gap≤b.gap))
    (col : SameGap (v::vs)) (later : 14≤F-v.gap) :
    4*2^F≤(raw F (v::vs)).natAbs := by
  let d:=v.gap
  let E:=F-d
  let bias:=v.plus
  let narrow:=vs.map (move d bias)
  have dv : d≤F := top v (by simp)
  have low (u : Step) (hu : u∈v::vs) : d≤u.gap := by
    rcases List.mem_cons.mp hu with rfl|hu
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp ord).1 u hu
  have range (u : Step) (hu : u∈v::vs) : d≤u.gap ∧ u.gap≤F := ⟨low u hu,top u hu⟩
  have head : (v::vs).map (move d bias)=⟨0,true⟩::narrow := by simp [move,d,bias,narrow]
  have newCap (u : Step) (hu : u∈(v::vs).map (move d bias)) : u.gap≤E := by
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hu
    exact Nat.sub_le_sub_right (top w hw) d
  have newCol:=colors d bias (v::vs) col low
  have newOrd:=ordered d bias (v::vs) ord
  rw [head] at newCol newOrd newCap
  have short : narrow.length≤2 := by simpa [narrow] using len
  have clean:=short_clean E (⟨0,true⟩::narrow) (by simp only [List.length_cons]; omega) newCap newCol
  have bound:=TargetGapRootBounds.bound 4 14 E 2 none narrow three later short
    (fun u hu=>newCap u (List.mem_cons_of_mem _ hu)) (List.pairwise_cons.mp newOrd).2 newCol
    (by simp) clean
  apply lift F d 4 bias (v::vs) dv range
  rwa [head]

end Erdos41.TargetGapSmallSuffix
#print axioms Erdos41.TargetGapSmallSuffix.separates
