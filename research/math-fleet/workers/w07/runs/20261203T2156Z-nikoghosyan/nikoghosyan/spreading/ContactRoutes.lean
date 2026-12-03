import Spreading

namespace W07Niko
open SimpleGraph
namespace Spreading

variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

/-- The part of a branch available to a spoke. On the distinguished branch, only the base is
available; all its remaining vertices are reserved for joining the two types of contacts. -/
def zone (S : Spreading G base) (i j : I) : Set V :=
  {x | x ∈ (S.leg j).path.support ∧ (j = i → x = base i)}

def corridor (S : Spreading G base) (i : I) : Set V :=
  {x | x ∈ (S.leg i).path.support.tail}

lemma base_mem_zone (S : Spreading G base) (i j : I) : base j ∈ S.zone i j :=
  ⟨(S.leg j).path.start_mem_support, fun eq ↦ congrArg base eq⟩

lemma zones_disjoint (S : Spreading G base) (i : I) {j k : I} (hne : j ≠ k) :
    Disjoint (S.zone i j) (S.zone i k) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ S.separate hne hx.1 hy.1

lemma zone_corridor_disjoint (S : Spreading G base) (i j : I) :
    Disjoint (S.zone i j) (S.corridor i) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  by_cases hji : j = i
  · have heq := hx.2 hji
    have hnd := (S.leg i).simple.support_nodup
    rw [← (S.leg i).path.cons_tail_support, List.nodup_cons] at hnd
    change x ∈ (S.leg i).path.support.tail at hy
    rw [heq] at hy
    exact hnd.1 hy
  · exact S.separate hji hx.1 (List.mem_of_mem_tail hy)

def hub (S : Spreading G base) (i : I) (tip : Bool) : V :=
  if tip then (S.leg i).tip else (S.leg i).path.getVert 1

lemma hub_mem_corridor (S : Spreading G base) (i : I) (ha : (S.leg i).path.length ≠ 0)
    (t : Bool) : S.hub i t ∈ S.corridor i := by
  let L := (S.leg i).path
  have hnil : ¬ L.Nil := by simpa [L] using ha
  change S.hub i t ∈ L.support.tail
  rw [← L.support_tail_of_not_nil hnil]
  cases t
  · exact L.tail.start_mem_support
  · exact L.tail.end_mem_support

structure Spoke (S : Spreading G base) (i j : I) (t : Bool) where
  route : G.Walk (base j) (S.hub i t)
  simple : route.IsPath
  confined : ∀ x ∈ route.support, x = S.hub i t ∨ x ∈ S.zone i j

lemma exists_A_spoke (S : Spreading G base) {i j : I} (hne : i ≠ j)
    (hn : (S.contacts i j).Nonempty) :
    ∃ W : S.Spoke i j true, (S.contacts i j).card ≤ W.route.length := by
  obtain ⟨Q, hQ, hlen, hsup⟩ := S.foreign_contact_route hne hn
  refine ⟨⟨Q, hQ, ?_⟩, hlen⟩
  intro x hx
  rcases hsup x hx with eq | hm
  · exact Or.inl eq
  · exact Or.inr ⟨hm, fun h ↦ (hne h.symm).elim⟩

def BSpoke (S : Spreading G base) {i j : I} (h : G.Adj (base j) (S.hub i false)) :
    S.Spoke i j false where
  route := h.toWalk
  simple := Walk.IsPath.of_adj h
  confined := by
    intro x hx
    rw [h.support_toWalk] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim (fun e ↦ Or.inr (e ▸ S.base_mem_zone i j)) Or.inl

/-- The two types of spokes meet opposite ends of the pivot's leg, except for its initial edge. -/
lemma exists_corridor_connector (S : Spreading G base) (i : I)
    (ha : (S.leg i).path.length ≠ 0) (s t : Bool) :
    ∃ R : G.Walk (S.hub i s) (S.hub i t), R.IsPath ∧
      R.length = (if s = t then 0 else (S.leg i).path.length - 1) ∧
      ∀ x ∈ R.support, x ∈ S.corridor i := by
  let L := (S.leg i).path
  have hnil : ¬ L.Nil := by simpa [L] using ha
  have hs : L.tail.IsPath := Walk.IsPath.mk' <| by
    rw [L.support_tail_of_not_nil hnil]
    exact (S.leg i).simple.support_nodup.tail
  have sub : ∀ x ∈ L.tail.support, x ∈ S.corridor i := by
    intro x hx
    rwa [L.support_tail_of_not_nil hnil] at hx
  have hsrev : ∀ x ∈ L.tail.reverse.support, x ∈ S.corridor i := by
    simpa only [Walk.support_reverse, List.mem_reverse] using sub
  by_cases e : s = t
  · subst t
    exact ⟨.nil, .nil, by simp, by simpa using S.hub_mem_corridor i ha s⟩
  · cases s <;> cases t <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq,
      not_true_eq_false, not_false_eq_true, reduceIte]
    · exact ⟨L.tail, hs, L.length_tail, sub⟩
    · exact ⟨L.tail.reverse, L.tail.isPath_reverse_iff.mpr hs, (Walk.length_reverse L.tail).trans L.length_tail, hsrev⟩

/-- Two distinct-contact spokes joined along the reserved corridor make a simple detour. -/
lemma exists_two_spoke_detour (S : Spreading G base) {i j k : I}
    (ha : (S.leg i).path.length ≠ 0) (hjk : j ≠ k) {s t : Bool}
    (J : S.Spoke i j s) (K : S.Spoke i k t) :
    ∃ D : G.Walk (base j) (base k), D.IsPath ∧
      D.length = J.route.length + K.route.length +
        (if s = t then 0 else (S.leg i).path.length - 1) ∧
      ∀ x ∈ D.support, x ∈ S.zone i j ∨ x ∈ S.zone i k ∨ x ∈ S.corridor i := by
  obtain ⟨R, hR, lenR, subR⟩ := S.exists_corridor_connector i ha s t
  have disj := Set.disjoint_left.mp (S.zone_corridor_disjoint i j)
  have disk := Set.disjoint_left.mp (S.zone_corridor_disjoint i k)
  have disjk := Set.disjoint_left.mp (S.zones_disjoint i hjk)
  have hJR : (J.route.append R).IsPath := by
    apply path_append_one_intersection J.simple hR
    intro x hx hr
    exact (J.confined x hx).resolve_right (fun hz ↦ disj hz (subR x hr))
  let D := (J.route.append R).append K.route.reverse
  have hm : D.IsPath := by
    apply path_append_one_intersection hJR (K.route.isPath_reverse_iff.mpr K.simple)
    intro x hx hy
    have hy' : x ∈ K.route.support := by simpa using hy
    apply (K.confined x hy').resolve_right
    intro hk
    rcases (J.route.mem_support_append_iff R).mp hx with hJ | hR'
    · rcases J.confined x hJ with eq | hj
      · exact disk hk (eq ▸ S.hub_mem_corridor i ha s)
      · exact disjk hj hk
    · exact disk hk (subR x hR')
  refine ⟨D, hm, ?_, ?_⟩
  · simp [D, lenR, Nat.add_right_comm]
  · intro x hx
    rcases ((J.route.append R).mem_support_append_iff K.route.reverse).mp hx with h | h
    · rcases (J.route.mem_support_append_iff R).mp h with hj | hr
      · rcases J.confined x hj with eq | hz
        · exact Or.inr <| Or.inr (eq ▸ S.hub_mem_corridor i ha s)
        · exact Or.inl hz
      · exact Or.inr <| Or.inr (subR x hr)
    · rcases K.confined x (by simpa using h) with eq | hz
      · exact Or.inr <| Or.inr (eq ▸ S.hub_mem_corridor i ha t)
      · exact Or.inr (Or.inl hz)

end Spreading
end W07Niko
