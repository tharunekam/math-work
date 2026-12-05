module
prelude
public import MovingSignedPeakFrequency

@[expose] public section
namespace Erdos41.MovingSignedDistinctPeaks
open CrossingHorizon MovingSignedGrid MovingSignedRanges
open CubicDeletionBox (pick pick_mem pick_nodup)

private theorem parity_split (js : List Nat) :
    (pick (fun j => j%2=0) js).length+(pick (fun j => j%2≠0) js).length=js.length := by
  classical
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : j%2=0
    · simp only [pick,List.filter_cons,decide_eq_true hj,decide_eq_false (not_not_intro hj),if_true,if_false,List.length_cons] at *
      omega
    · simp only [pick,List.filter_cons,decide_eq_false hj,decide_eq_true hj,if_true,if_false,List.length_cons] at *
      omega

private theorem separated_two (b t i j : Nat) (away : i+2≤j) : 8*scale b t i≤2*scale b t j := by
  have lo := separated b t i (i+1) (by omega)
  have hi := separated b t (i+1) j (by omega)
  omega

private theorem image_distinct (xs : List Nat) (h : Nat → Nat) (nd : xs.Nodup)
    (one : ∀i∈xs,∀j∈xs,h i=h j → i=j) : (xs.map h).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro hi
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp hi
      have same := one i List.mem_cons_self j (List.mem_cons_of_mem _ hj) eq.symm
      exact absent (same ▸ hj)
    · exact ih rest (fun x hx y hy eq => one x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) eq)

/-- Among any family of scale intervals [b+2m_j,b+8m_j) containing
marked ranks, at least half as many distinct marked ranks occur. -/
theorem representatives (b t : Nat) (js : List Nat) (nd : js.Nodup) (P : Nat → Prop)
    (marks : ∀j∈js,∃i,b+2*scale b t j≤i ∧ i<b+8*scale b t j ∧ P i) :
    ∃xs,xs.Nodup ∧ js.length≤2*xs.length ∧ ∀i∈xs,P i ∧ ∃j∈js,b+2*scale b t j≤i ∧ i<b+8*scale b t j := by
  classical
  let even := pick (fun j => j%2=0) js
  let odd := pick (fun j => j%2≠0) js
  have sum := parity_split js
  change even.length+odd.length=js.length at sum
  have half : ∃cs : List Nat,cs.Nodup ∧ cs⊆js ∧ js.length≤2*cs.length ∧ ∀i∈cs,∀j∈cs,i%2=j%2 := by
    by_cases le : odd.length≤even.length
    · refine ⟨even,pick_nodup _ nd,fun _ hj => (pick_mem.mp hj).1,by omega,?_⟩
      intro i hi j hj; exact (pick_mem.mp hi).2.trans (pick_mem.mp hj).2.symm
    · refine ⟨odd,pick_nodup _ nd,fun _ hj => (pick_mem.mp hj).1,by omega,?_⟩
      intro i hi j hj
      have a := (pick_mem.mp hi).2
      have b' := (pick_mem.mp hj).2
      change i%2≠0 at a; change j%2≠0 at b'
      omega
  obtain ⟨cs,distinct,into_,large,color⟩ := half
  let hit (j : Nat) := if h : j∈js then Classical.choose (marks j h) else 0
  have spec (j : Nat) (hj : j∈cs) : b+2*scale b t j≤hit j ∧ hit j<b+8*scale b t j ∧ P (hit j) := by
    dsimp only [hit]; rw [dif_pos (into_ hj)]; exact Classical.choose_spec (marks j (into_ hj))
  have diff (i : Nat) (hi : i∈cs) (j : Nat) (hj : j∈cs) (lt : i<j) : hit i<hit j := by
    have parity := color i hi j hj
    have apart : i+2≤j := by omega
    have disjoint := separated_two b t i j apart
    have left := (spec i hi).2.1
    have right := (spec j hj).1
    omega
  refine ⟨cs.map hit,?_,by simpa only [List.length_map] using large,?_⟩
  · apply image_distinct cs hit distinct
    intro i hi j hj eq
    by_cases lt : i<j
    · exact False.elim ((Nat.ne_of_lt (diff i hi j hj lt)) eq)
    · by_cases gt : j<i
      · exact False.elim ((Nat.ne_of_lt (diff j hj i hi gt)) eq.symm)
      · omega
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have h := spec j hj
    exact ⟨h.2.2,j,into_ hj,h.1,h.2.1⟩

theorem many (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (d b t G u w : Nat) (cap : ∀i,f i≤(d*(i+1))^3) (bp : 0<b) (tp : 0<t) (Gp : 0<G)
    (constant : 36*(216*d^3)≤2^u) (factor : 144*(216*d^3)≤2^w) :
    ∃xs,xs.Nodup ∧ 4*t≤u+w*(162*G+2*xs.length) ∧
      ∀i∈xs,b≤i ∧ i<b*2^(24*t) ∧ f i+G*(i+1)^2<f (i+1) := by
  obtain ⟨js,nd,range_,ct,wit⟩ := MovingSignedPeakFrequency.many f inc valid d b t G u w cap bp tp Gp constant factor
  obtain ⟨xs,dist,count_,props⟩ := representatives b t js nd (fun i => f i+G*(i+1)^2<f (i+1)) wit
  refine ⟨xs,dist,Nat.le_trans ct (Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.add_le_add_left count_ _)) u),?_⟩
  intro i hi
  obtain ⟨spike,j,hj,lo,less⟩ := props i hi
  have upper := edge b t j tp (Nat.le_of_lt (List.mem_range.mp (range_ hj)))
  exact ⟨by omega,by omega,spike⟩

end Erdos41.MovingSignedDistinctPeaks
#print axioms Erdos41.MovingSignedDistinctPeaks.representatives
#print axioms Erdos41.MovingSignedDistinctPeaks.many
