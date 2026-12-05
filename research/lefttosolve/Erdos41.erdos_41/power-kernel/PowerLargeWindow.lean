module
prelude
public import PowerSlots
public import ThreeHalvesSeparation
public import FloorTripleDifference

@[expose] public section
namespace Erdos41.PowerLargeWindow
open ThreeHalvesZero PowerSlots PowerTermWalk

private theorem divided (D e : Nat) (h : e≤D) : w D e/2^D=floorValue e := by
  have pw : 2^D=2^e*2^(D-e) := by rw [←Nat.pow_add]; congr 1 <;> omega
  rw [w,pw,Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
  rfl

private theorem divlist (D : Nat) (xs : List Nat) (h : ∀ e∈xs, e≤D) :
    (xs.map (w D)).map (fun x => x/2^D)=xs.map floorValue := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,divided D x (h x (by simp)),ih (fun e he => h e (List.mem_cons_of_mem x he))]

private theorem raw_small (D : Nat) (xs ys : List Nat) (c : Candidate D xs ys) :
    (state D xs ys).natAbs<3*2^D := by
  apply FloorTripleDifference.small (2^D) (Nat.pow_pos (by decide)) (xs.map (w D)) (ys.map (w D))
  · simpa using c.budget
  · simpa only [List.length_map,←c.length] using c.budget
  · rw [divlist D xs c.boundedL,divlist D ys c.boundedR]
    exact c.rounded

private theorem trimmed (D : Nat) (ts : List Slot) (late : 38≤D)
    (top : ∀ t∈ts, t.gap≤D) (len : ts.length≤5)
    (ord : ts.Pairwise (fun a b => a.gap≤b.gap))
    (c : Candidate D (D::side D true ts) (side D false ts)) : False := by
  have initial : state D [D] []=((3^D:Nat):Int) := by simp [state,w]
  have hz := no_zero_prefix D ts [D] [] top (by simp) (by simpa using c)
  rw [initial] at hz
  have big := ThreeHalvesSeparation.beyond D late ts len top ord hz
  have final := finish D ts [D] [] top
  rw [initial] at final
  simp only [List.cons_append,List.nil_append] at final
  rw [final] at big
  have small := raw_small D _ _ c
  omega

theorem transfer {D : Nat} {xs ys a b : List Nat} (c : Candidate D xs ys)
    (left : xs.Perm a) (right : ys.Perm b) : Candidate D a b := by
  refine ⟨fun e he => c.boundedL e (left.mem_iff.mpr he),fun e he => c.boundedR e (right.mem_iff.mpr he),
    fun e he => c.largeL e (left.mem_iff.mpr he),fun e he => c.largeR e (right.mem_iff.mpr he),
    fun e he hy => c.disjoint e (left.mem_iff.mpr he) (right.mem_iff.mpr hy),?_,?_,?_⟩
  · rw [←left.length_eq]; exact c.budget
  · rw [←left.length_eq,←right.length_eq]; exact c.length
  · rw [←(left.map floorValue).sum_nat,←(right.map floorValue).sum_nat]
    exact c.rounded

def slot (D : Nat) (b : Bool) (e : Nat) : Slot := ⟨D-e,b⟩

private theorem read (D : Nat) (b c : Bool) (xs : List Nat) (top : ∀ e∈xs, e≤D) :
    side D b (xs.map (slot D c))=(if c=b then xs else []) := by
  induction xs with
  | nil => simp [side]
  | cons e xs ih =>
    have de := top e (by simp)
    have tail := ih (fun u hu => top u (List.mem_cons_of_mem e hu))
    have decode : D-(D-e)=e := by omega
    cases b <;> cases c <;> simp [side,slot,decode] at tail ⊢ <;> exact tail

private theorem side_perm (D : Nat) (b : Bool) {xs ys : List Slot} (h : xs.Perm ys) :
    (side D b xs).Perm (side D b ys) := (h.filter (fun t : Slot => t.plus==b)).map (fun t : Slot => D-t.gap)

/-- A disjoint rounded collision with the maximum exponent on its positive
side cannot have largest exponent at or above 38. -/
theorem excludes (D : Nat) (xs ys : List Nat) (c : Candidate D xs ys) (topL : D∈xs)
    (late : 38≤D) : False := by
  let xr := xs.erase D
  let original := (xr.map (slot D true))++(ys.map (slot D false))
  let cmp (a b : Slot) := decide (a.gap≤b.gap)
  let ts := original.mergeSort cmp
  have p : ts.Perm original := List.mergeSort_perm original cmp
  have less : ts.Pairwise (fun a b => a.gap≤b.gap) := by
    have h := List.pairwise_mergeSort (le:=cmp)
      (fun a b c ab bc => by simp [cmp] at * <;> omega)
      (fun a b => by simp [cmp] <;> omega) original
    simpa [ts,cmp] using h
  have bounded (e : Nat) (he : e∈xr) : e≤D := c.boundedL e (List.mem_of_mem_erase he)
  have src (b : Bool) :
      side D b original=(if true=b then xr else [])++(if false=b then ys else []) := by
    rw [show original=(xr.map (slot D true))++(ys.map (slot D false)) from rfl,
      side_append,read D b true xr bounded,read D b false ys c.boundedR]
  have ps := side_perm D true p
  have ns := side_perm D false p
  rw [src] at ps ns
  simp only [if_true,Bool.false_eq_true,if_false,List.append_nil,Bool.true_eq_false,List.nil_append] at ps ns
  have erased : xs.Perm (D::xr) := List.perm_cons_erase topL
  have cc := transfer c (erased.trans (ps.symm.cons D)) ns.symm
  have sz := erased.length_eq
  have full := p.length_eq
  have mb := c.budget
  have balance := c.length
  have length : ts.length≤5 := by
    simp only [original,List.length_append,List.length_map] at full
    simp only [List.length_cons] at sz
    omega
  have bounds (s : Slot) (hs : s∈ts) : s.gap≤D := by
    have hm := p.mem_iff.mp hs
    rcases List.mem_append.mp hm with a|a
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp a
      exact Nat.sub_le _ _
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp a
      exact Nat.sub_le _ _
  exact trimmed D ts late bounds length less cc

end Erdos41.PowerLargeWindow
#print axioms Erdos41.PowerLargeWindow.excludes
