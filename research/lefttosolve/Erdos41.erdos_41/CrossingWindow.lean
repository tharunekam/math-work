module
prelude
public import CrossingHorizon
public import FrontierViability

@[expose] public section
namespace Erdos41.CrossingWindow
open CrossingBoxes CrossingHorizon CubicWindowPacking

noncomputable def crossing (f : Nat → Nat) (t : Nat) : Nat :=
  by classical
     exact if yes : ∃k,t≤f k then Classical.choose (FrontierViability.minimum yes) else 0

theorem crossing_spec {f : Nat → Nat} {t : Nat} (yes : ∃k,t≤f k) :
    t≤f (crossing f t) ∧ ∀j,t≤f j → crossing f t≤j := by
  simpa only [crossing,dif_pos yes] using Classical.choose_spec (FrontierViability.minimum yes)

/-- The first crossing of a pair sum and the next s indices all fit in
one signed window, with an explicit integer error independent of the pair. -/
theorem crossing_span {f : Nat → Nat} {G D m r a b s : Nat} (inc : Increasing f) (gap : Gaps f G)
    (horizon : 2*f (3*m)≤f (D*m)) (_pos : 0<m) (le : r≤m) (am : a<m) (bm : b<m) (sr : s<r) :
    let i := m+a
    let j := 2*m+b
    let S := f i+f j
    let c := crossing f S
    i<j ∧ j<c+s ∧ S≤f (c+s) ∧ f (c+s)≤S+(G*(D+1)^2)*(m*m*r) := by
  dsimp only
  let i := m+a
  let j := 2*m+b
  let S := f i+f j
  let c := crossing f S
  change i<j ∧ j<c+s ∧ S≤f (c+s) ∧ f (c+s)≤S+(G*(D+1)^2)*(m*m*r)
  have ij : i<j := by dsimp [i,j]; omega
  have id : i≤3*m := by dsimp [i]; omega
  have jd : j≤3*m := by dsimp [j]; omega
  have ii : 0<i := by dsimp [i]; omega
  have fi : 0<f i := Nat.lt_of_le_of_lt (Nat.zero_le _) (inc 0 i ii)
  have upper : S≤f (D*m) := Nat.le_trans (by
    change f i+f j≤2*f (3*m)
    have a := mono inc id
    have b := mono inc jd
    omega) horizon
  obtain ⟨reached,first⟩ := crossing_spec (f:=f) (t:=S) ⟨D*m,upper⟩
  have stop : c≤D*m := first _ upper
  have after : j<c := by
    by_cases ge : c≤j
    · have top := mono inc ge
      have strictT : f j<S := by dsimp [S]; omega
      change S≤f c at reached
      omega
    · omega
  have prev : f (c-1)<S := by
    by_cases h : S≤f (c-1)
    · have e : c≤c-1 := first _ h
      omega
    · omega
  have pred_succ : c-1+1=c := by omega
  have step := gap (c-1)
  rw [pred_succ] at step
  have identity : (D+1)*m=D*m+m := by rw [Nat.add_mul,Nat.one_mul]
  have top : c+s≤(D+1)*m := by omega
  have delta := Nat.mul_le_mul_left G (Nat.pow_le_pow_left (show c≤(D+1)*m by omega) 2)
  let E := G*((D+1)*m)^2
  have lead : f c≤S+E := by
    dsimp [E]
    omega
  have later := span gap c s ((D+1)*m) top
  have weight := Nat.mul_le_mul_right E (show s+1≤r by omega)
  rw [Nat.add_mul,Nat.one_mul] at weight
  have idWeight : r*E=(G*(D+1)^2)*(m*m*r) := by dsimp only [E]; grind only
  have result : f (c+s)≤S+r*E := by change f (c+s)≤f c+s*E at later; omega
  rw [idWeight] at result
  exact ⟨ij,by omega,Nat.le_trans reached (mono inc (Nat.le_add_right c s)),result⟩

noncomputable def record (f : Nat → Nat) (m : Nat) (t : Triple) : Row :=
  let i := m+t.1
  let j := 2*m+t.2.1
  ⟨f i,f j,f (crossing f (f i+f j)+t.2.2)⟩

theorem block_row {f : Nat → Nat} {G D m r : Nat} (inc : Increasing f) (gap : Gaps f G)
    (horizon : 2*f (3*m)≤f (D*m)) (pos : 0<m) (le : r≤m) {t : Triple} (ht : t∈box m r) :
    (record f m t).valid (fun a => ∃i,f i=a) ∧
      -(((G*(D+1)^2)*(m*m*r) : Nat) : Int)≤(record f m t).signedValue ∧ (record f m t).signedValue≤0 := by
  obtain ⟨a,b,s⟩ := t
  obtain ⟨am,bm,sr⟩ := mem_box.mp ht
  obtain ⟨ij,jc,lower,upper⟩ := crossing_span inc gap horizon pos le am bm sr
  constructor
  · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,inc _ _ ij,inc _ _ jc⟩
  · change -((G*(D+1)^2*(m*m*r) : Nat) : Int)≤(f (m+a):Int)+f (2*m+b)-f (crossing f (f (m+a)+f (2*m+b))+s) ∧
      (f (m+a):Int)+f (2*m+b)-f (crossing f (f (m+a)+f (2*m+b))+s)≤0
    constructor <;> omega

end Erdos41.CrossingWindow
#print axioms Erdos41.CrossingWindow.crossing_span
#print axioms Erdos41.CrossingWindow.block_row
