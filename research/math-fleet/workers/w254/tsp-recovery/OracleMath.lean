import PathInvariant
import Relabel

namespace OMA.TspRecovery
open OMA.S_mo_515627

abbrev labelAt (U : List Nat) (i : Nat) : Nat := U[i]?.getD 0

/-- The query buffer is constrained only in the square that has actually been loaded. -/
def MatrixFor (U : List Nat) (q h : Nat → Nat → ℝ) : Prop :=
  ∀ i j, i < U.length → j < U.length → q i j = h (labelAt U i) (labelAt U j)

/-- An arbitrary legal implementation of the endpoint oracle gives an optimal
route on the original labels, with both returned indices in the active array. -/
theorem oracle_route (oracle : EdgeOracle) (valid : validEndpoints oracle)
    (U : List Nat) (hu : U.Nodup) (hk : 2 ≤ U.length)
    (q h : Nat → Nat → ℝ) (hs : ∀ i j, h i j = h j i) (mat : MatrixFor U q h) :
    let ans := oracle U.length q
    ans.1 < U.length ∧ ans.2 < U.length ∧ ∃ r : Route Nat,
      r.start = labelAt U ans.1 ∧ r.finish = labelAt U ans.2 ∧
      minimumOn U (fun t => t.cost h) r := by
  dsimp only
  obtain ⟨t, best, first, last⟩ := valid U.length q hk
  have contains_first := List.mem_of_head? first
  have contains_last := List.mem_of_getLast? last
  have iLt := List.mem_range.mp (best.1.mem_iff.mp (contains_first : _ ∈ t))
  have jLt := List.mem_range.mp (best.1.mem_iff.mp (contains_last : _ ∈ t))
  refine ⟨iLt,jLt,?_⟩
  let f := labelAt U
  let h' := fun i j => h (f i) (f j)
  have same := admissiblePath_congr (undirected q) (undirected h') t
    (undirected_agree_on_range q h' mat)
  have opt := relabel_optimal U rfl hu h hs t (same.mp best)
  have size : 2 ≤ (t.map f).length := by
    have len := opt.1.length_eq
    rw [len]
    exact hk
  obtain ⟨r,hr⟩ := route_of_list (t.map f) size
  obtain ⟨rhead,rlast⟩ := route_ends r
  rw [hr,List.head?_map,first] at rhead
  rw [hr,List.getLast?_map,last] at rlast
  refine ⟨r,(Option.some.inj rhead).symm,(Option.some.inj rlast).symm,?_⟩
  refine ⟨hr.symm ▸ opt.1,?_⟩
  intro s perm
  have le := opt.2 s.vertices perm
  change pathCost h (t.map f) ≤ pathCost h s.vertices at le
  rwa [← hr,pathCost_vertices,pathCost_vertices] at le

theorem symmetric_shifted (h : Nat → Nat → ℝ) (symm : ∀ i j, h i j = h j i)
    (p : Nat → ℝ) (i j : Nat) : shifted h p i j = shifted h p j i := by
  unfold shifted
  rw [symm i j,add_assoc,add_comm (p i) (p j),← add_assoc]

/-- The physical selector at PC 92 emits the endpoint opposite the persistent terminal. -/
theorem oracle_pinned (oracle : EdgeOracle) (valid : validEndpoints oracle) (hp : endpointStep)
    (U : List Nat) (hu : U.Nodup) (hk : 2 ≤ U.length)
    (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i)
    (a b : Nat) (W : ℝ) (hw : 0 ≤ W) (bound : ∀ x y, |w x y| ≤ W)
    (seed : Route Nat) (seedPerm : seed.vertices.Perm U) (seedEnd : seed.endsAt b)
    (q : Nat → Nat → ℝ) (mat : MatrixFor U q
        (shifted w (pin w a b ((6 * (U.length : ℝ) + 1) * (W + 1))))) :
    let ans := oracle U.length q
    let selected := if labelAt U ans.1 = b then ans.2 else ans.1
    selected < U.length ∧ ∃ s, PinnedOptimal w a b U (labelAt U selected :: s) := by
  dsimp only
  obtain ⟨hi,hj,r,first,last,best⟩ :=
    oracle_route oracle valid U hu hk q _ (symmetric_shifted w symm _) mat
  have cert := pinned_answer hp hu w symm a b W hw bound seed seedPerm seedEnd r best
  obtain ⟨rh,rl⟩ := route_ends r
  by_cases hb : labelAt U (oracle U.length q).1 = b
  · have rb := first.trans hb
    simp only [if_pos hb]
    simp only [if_pos rb] at cert
    have hd : r.vertices.reverse.head? = some (labelAt U (oracle U.length q).2) := by
      rw [List.head?_reverse,rl,last]
    obtain ⟨s,eq⟩ := List.head?_eq_some_iff.mp hd
    exact ⟨hj,s,eq ▸ cert⟩
  · have rb : r.start ≠ b := fun h => hb (first.symm.trans h)
    simp only [if_neg hb]
    simp only [if_neg rb] at cert
    rw [first] at rh
    obtain ⟨s,eq⟩ := List.head?_eq_some_iff.mp rh
    exact ⟨hi,s,eq ▸ cert⟩

end OMA.TspRecovery
