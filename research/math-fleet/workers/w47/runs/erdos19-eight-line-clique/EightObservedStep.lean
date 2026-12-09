import EightNormalizedStep
import EightMarkings

namespace Erdos19.EightSearch
open EightExtend

structure ObservedRow where
  marked : List Nat
  unmarked : List Nat
  fresh : Nat

def observe (sig : Nat → Nat) (on : Nat → Bool) : List Nat → ObservedRow
  | [] => ⟨[],[],0⟩
  | p::ps =>
    let s:=observe sig on ps
    if on p then
      if sig p=0 then {s with fresh:=s.fresh+1}
      else {s with marked:=sig p::s.marked}
    else if sig p=0 then s else {s with unmarked:=sig p::s.unmarked}

def occupied (points : List Nat) (sig : Nat → Nat) :=
  (points.map sig).filter (fun m => m!=0)

theorem old_partition (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool) :
    (occupied points sig).Perm ((observe sig on points).marked++(observe sig on points).unmarked) := by
  induction points with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    cases selected : on p with
    | false =>
      by_cases z : sig p=0
      · simpa [occupied,observe,selected,z] using ih
      · simpa [occupied,observe,selected,z] using (ih.cons (sig p)).trans List.perm_middle.symm
    | true =>
      by_cases z : sig p=0
      · simpa [occupied,observe,selected,z] using ih
      · simpa [occupied,observe,selected,z] using ih.cons (sig p)

theorem new_partition (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool)
    (bit : Nat) (positive : 0<bit) :
    (occupied points (fun p => promote (sig p) bit (on p))).Perm
      ((observe sig on points).marked.map (·+bit) ++
       ((observe sig on points).unmarked ++ List.replicate (observe sig on points).fresh bit)) := by
  induction points with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    cases chosen : on p with
    | false =>
      by_cases z : sig p=0
      · simpa [occupied,observe,promote,chosen,z] using ih
      · simpa [occupied,observe,promote,chosen,z] using (ih.cons (sig p)).trans List.perm_middle.symm
    | true =>
      by_cases z : sig p=0
      · have moved := (ih.cons bit).trans
          (List.perm_middle.symm.trans (List.perm_middle.symm.append_left _))
        simpa [occupied,observe,promote,chosen,z,Nat.ne_of_gt positive,List.replicate_succ] using moved
      · have nz : sig p+bit≠0 := by omega
        simpa [occupied,observe,promote,chosen,z,nz] using ih.cons (sig p+bit)

theorem observation_size (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool) :
    (observe sig on points).marked.length+(observe sig on points).fresh=points.countP on := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    cases mark : on p <;> by_cases z : sig p=0 <;>
      simp [observe,mark,z,List.countP_cons] at * <;> omega

private theorem marked_list (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool) :
    (observe sig on points).marked =
      (points.filter (fun p => on p && (sig p!=0))).map sig := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    cases h : on p <;> by_cases z : sig p=0 <;> simp [observe,h,z,ih]

private theorem distinct_map (xs : List Nat) (sig : Nat → Nat) (nd : xs.Nodup)
    (inj : ∀ p∈xs,∀ q∈xs,sig p=sig q → p=q) : (xs.map sig).Nodup := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨absent,tail⟩:=List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro member
    obtain ⟨q,hq,eq⟩:=List.mem_map.mp member
    have same := inj p (by simp) q (by simp [hq]) eq.symm
    exact absent (same.symm ▸ hq)

theorem marking_disjoint (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool)
    (nd : points.Nodup) (linear : ∀ p∈points,∀ q∈points,p≠q →
      on p=true → on q=true → sig p &&& sig q=0) :
    let marked:=(observe sig on points).marked
    marked.Nodup ∧ ∀ m∈marked,∀ n∈marked,m≠n → m &&& n=0 := by
  dsimp only
  rw [marked_list]
  let picked:=points.filter (fun p => on p && (sig p!=0))
  have member {p} (h : p∈picked) : p∈points ∧ on p=true ∧ sig p≠0 := by
    simpa [picked] using h
  constructor
  · apply distinct_map picked sig (nd.filter _)
    intro p hp q hq same
    by_contra different
    have zero := linear p (member hp).1 q (member hq).1 different (member hp).2.1 (member hq).2.1
    rw [same,Nat.and_self] at zero
    exact (member hq).2.2 zero
  · intro m hm n hn ne
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hn
    exact linear p (member hp).1 q (member hq).1 (fun h => ne (congrArg sig h))
      (member hp).2.1 (member hq).2.1

/-- Completeness of either executable extension step for an actual point
set. Repeated columns, unused points, and permuted old columns are allowed. -/
theorem visit_observed_row (bit spent : Nat) (last : Bool)
    (points before : List Nat) (sig : Nat → Nat) (on : Nat → Bool)
    (positive : 0<bit) (distinct : points.Nodup)
    (same : before.Perm (occupied points sig))
    (linear : ∀ p∈points,∀ q∈points,p≠q → on p=true → on q=true → sig p &&& sig q=0)
    (small : 3≤points.countP on) (large : points.countP on≤5)
    (space : (occupied points (fun p => promote (sig p) bit (on p))).length≤13)
    (budget : spent+E19Seven.cost (points.countP on)+(if last then 0 else 2)≤23)
    (full : last=false ∨ (occupied points (fun p => promote (sig p) bit (on p))).length=13) :
    ∃ after, (after,spent+E19Seven.cost (points.countP on))∈appendLine bit last before spent ∧
      after.Perm (occupied points (fun p => promote (sig p) bit (on p))) := by
  let s:=observe sig on points
  have old := same.trans (old_partition points sig on)
  have next := new_partition points sig on bit positive
  have oldLength := old.length_eq
  have newLength := next.length_eq
  simp only [List.length_append,List.length_map,List.length_replicate] at oldLength newLength
  have total : before.length+s.fresh =
      (occupied points (fun p => promote (sig p) bit (on p))).length := by
    dsimp [s]
    omega
  obtain ⟨nd,disjoint⟩:=marking_disjoint points sig on distinct linear
  have cardinality := observation_size points sig on
  obtain ⟨after,hit,aligned⟩ := normalized_addition bit spent s.fresh last before s.marked s.unmarked
    old nd disjoint (by simpa only [s,cardinality] using small)
    (by simpa only [s,cardinality] using large) (by simpa only [total] using space)
    (by simpa only [s,cardinality] using budget) (by simpa only [total] using full)
  refine ⟨after,?_,?_⟩
  · simpa only [s,cardinality] using hit
  · exact aligned.trans (by simpa only [s,List.append_assoc] using next.symm)

#print axioms visit_observed_row
end Erdos19.EightSearch
