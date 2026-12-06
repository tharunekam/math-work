import ExplicitGraphCore
import SparseBits

namespace Erdos64BoundedCycles

/-- The 210-bit field at vertex v lists every edge position incident with v. -/
private def vertexStars : ℕ := 0x3ffffc0000000000000000000000000000000000000000000000080000ffffe00000000000000000000000000000000000000000010000200007fffe00000000000000000000000000000000000000200004000100007fffc0000000000000000000000000000000000400008000200010000ffff00000000000000000000000000000008000100004000200020003fff80000000000000000000000000010000200008000400040008001fff80000000000000000000000020000400010000800080010004001fff00000000000000000000040000800020001000100020008004003ffc0000000000000000008000100004000200020004001000800800ffe00000000000000010000200008000400040008002001001002007fe00000000000002000040001000080008001000400200200401007fc0000000000040000800020001000100020008004004008020100ff00000000008000100004000200020004001000800801004020203f80000000100002000080004000400080020010010020080404081f80000002000040001000080008001000400200200401008081041f00000040000800020001000100020008004004008020101020843c0000080001000040002000200040010008008010040202041088e0000100002000080004000400080020010010020080404082112600002000040001000080008001000400200200401008081042254000040000800020001000100020008004004008020101020844b

private def vertexStar (v : ℕ) : ℕ :=
  (vertexStars >>> (210*v)) % 2^210

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem incident_stars : ∀ a : Fin 21, ∀ b : Fin a.val,
    (vertexStar a).testBit (triangularIndex a b) = true ∧
    (vertexStar b).testBit (triangularIndex a b) = true := by
  decide +kernel

private def movingStars (start : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    if x = start then movingStars (start+1) xs
    else vertexStar start ||| movingStars (start+1) xs

private theorem movingStars_hit {xs : List ℕ} {start i x edge : ℕ}
    (atIndex : xs[i]? = some x) (moved : x ≠ start+i)
    (incident : (vertexStar (start+i)).testBit edge = true) :
    (movingStars start xs).testBit edge = true := by
  induction xs generalizing start i with
  | nil => simp at atIndex
  | cons head tail ih =>
    cases i with
    | zero =>
      change some head = some x at atIndex
      have same := Option.some.inj atIndex
      subst x
      simp only [Nat.add_zero] at moved incident
      simp only [movingStars,if_neg moved,Nat.testBit_or,incident,Bool.true_or]
    | succ i =>
      change tail[i]? = some x at atIndex
      have shift : start+(i+1) = start+1+i := by omega
      rw [shift] at moved incident
      have tailHit := ih (start := start+1) atIndex moved incident
      by_cases same : head = start
      · simpa only [movingStars,if_pos same] using tailHit
      · simp only [movingStars,if_neg same,Nat.testBit_or,tailHit,Bool.or_true]

private theorem unmoved_name {xs : List ℕ} {i edge : ℕ} (inside : i < xs.length)
    (clear : (movingStars 0 xs).testBit edge = false) (incident : (vertexStar i).testBit edge = true) :
    name xs 0 i = i := by
  have atIndex : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
  have fixed : xs[i] = i := by
    by_contra moved
    have hit := movingStars_hit (start := 0) atIndex (by simpa only [Nat.zero_add] using moved)
      (by simpa only [Nat.zero_add] using incident)
    simp [clear] at hit
  simp only [name,atIndex,Option.getD_some,fixed]

/-- A single mask containment verifies every image edge whose endpoints are fixed.
The remaining edges are checked against their actual images. -/
def movingCopy (k n parent pivot neighbor order child : ℕ) (names : List ℕ) : Bool :=
  let adj := augmentedMask n parent pivot neighbor
  let moved := child &&& movingStars 0 names
  let fixed := child ^^^ moved
  decide (order ≤ 21 ∧ pivot ≠ neighbor ∧ names.length = order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun v => decide (v < k)) &&
  decide (fixed &&& extendedEdgeMask n parent pivot neighbor = fixed) &&
  W402.SparseBits.allBits (fun i =>
    let e := edgeAt i
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      adj (name names 0 e.1) (name names 0 e.2)) 210 moved

theorem movingCopy_sound (k n parent pivot neighbor child : ℕ) (r : SearchRow) (names : List ℕ)
    (encoded : r.edges = unpackEdges child r.order)
    (checked : movingCopy k n parent pivot neighbor r.order child names = true) :
    copyWith k (augmentedMask n parent pivot neighbor) r names = true := by
  simp only [movingCopy,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨size,different,length,marks,distinct⟩,inside⟩,subset⟩,selected⟩ := checked
  simp only [copyWith,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨length,marks,distinct⟩,?_⟩,?_⟩
  · simpa only [List.all_eq_true,decide_eq_true_eq] using inside
  · rintro ⟨a,b⟩ member
    rw [encoded] at member
    obtain ⟨bound,ordered,bit⟩ := (mem_unpacked_edges _ _ _ _).mp member
    let fa : Fin 21 := ⟨a,by omega⟩
    let fb : Fin fa.val := ⟨b,ordered⟩
    have support := incident_stars fa fb
    have coordinate := coordinates_at_index fa fb
    change edgeAt (triangularIndex a b) = (a,b) at coordinate
    change (vertexStar a).testBit (triangularIndex a b) = true ∧
      (vertexStar b).testBit (triangularIndex a b) = true at support
    cases touched : (movingStars 0 names).testBit (triangularIndex a b) with
    | true =>
      have present : (child &&& movingStars 0 names).testBit (triangularIndex a b) = true := by
        simp only [Nat.testBit_and,bit,touched,Bool.true_and]
      have atEdge := W402.SparseBits.allBits_sound _ _ _ _ selected present
      simpa only [coordinate,Bool.and_eq_true,decide_eq_true_eq] using atEdge
    | false =>
      have vertexA := unmoved_name (xs := names) (i := a) (by omega) touched support.1
      have vertexB := unmoved_name (xs := names) (i := b) (by omega) touched support.2
      refine ⟨⟨by omega,by omega⟩,?_⟩
      rw [vertexA,vertexB,augmentedMask_edges]
      apply edge_subset_in_extension different subset
      apply (mem_unpacked_edges _ _ _ _).mpr
      exact ⟨bound,ordered,by simp [Nat.testBit_xor,Nat.testBit_and,bit,touched]⟩

end Erdos64BoundedCycles

#print axioms Erdos64BoundedCycles.movingCopy_sound
