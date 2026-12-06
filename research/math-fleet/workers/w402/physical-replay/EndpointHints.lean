import EndpointPlacement
import EndpointCycles
import PathHints

/-! A path supported by the current finite placement excludes its closing edge in a dyadic-cycle-free graph. -/

namespace W402.GrowthProgram
open SimpleGraph W402.EndpointMasks

def boardNeighbors (g : Board) (x : Nat) : List Nat :=
  (List.range 22).filter (fun y => decide (x < 22) && g.bits.testBit (undirectedSlot x y))

private theorem board_member {g : Board} {x y : Nat} :
    y ∈ boardNeighbors g x ↔ y < 22 ∧ x < 22 ∧ g.bits.testBit (undirectedSlot x y) = true := by
  simp [boardNeighbors]

private theorem board_edge {V : Type*} {G : SimpleGraph V} {a b : V} {g : Board}
    (p : Placement G.Adj a b g) {x y : Nat} (seen : y ∈ boardNeighbors g x) :
    x < g.size ∧ y < g.size ∧ G.Adj (p.name x) (p.name y) := by
  obtain ⟨hy,hx,bit⟩ := board_member.mp seen
  rcases Nat.le_total x y with h | h
  · simp only [undirectedSlot, Nat.min_eq_left h, Nat.max_eq_right h] at bit
    exact p.holds x y hx hy bit
  · simp only [undirectedSlot, Nat.min_eq_right h, Nat.max_eq_left h] at bit
    obtain ⟨yy,xx,edge⟩ := p.holds y x hy hx bit
    exact ⟨xx, yy, edge.symm⟩

theorem path_hints_exclude {V : Type*} (G : SimpleGraph V) {a b : V} {g : Board}
    (p : Placement G.Adj a b g) (bank : Nat → PathEntry) (ids : List Nat)
    (checked : ∀ i ∈ ids, ∃ tail, (bank i).checked 22 tail = true)
    {x y : Nat} (hx : x < g.size) (hy : y < g.size)
    (hit : (blockedBy bank ids g.bits x).testBit y = true)
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) : ¬ G.Adj (p.name x) (p.name y) := by
  intro closing
  obtain ⟨u,v,length,orientation,kind,path⟩ := blockedBy_sound bank ids (boardNeighbors g)
    (fun a b ha hb bit => board_member.mpr ⟨hb,ha,bit⟩) checked hit
  have bound (u v : Nat) (mem : v ∈ boardNeighbors g u) : v < g.size := (board_edge p mem).2.1
  have real (u v : Nat) (mem : v ∈ boardNeighbors g u) : G.Adj (p.name u) (p.name v) :=
    (board_edge p mem).2.2
  have loop (inside : u < g.size) (edge : G.Adj (p.name v) (p.name u)) : False := by
    rcases kind with rfl | rfl | rfl
    · exact free 2 (by decide) (contains_cycle_of_hit G _ _ g.size 3 u v bound p.injective real inside
        (by decide) path edge)
    · exact free 3 (by decide) (contains_cycle_of_hit G _ _ g.size 7 u v bound p.injective real inside
        (by decide) path edge)
    · exact free 4 (by decide) (contains_cycle_of_hit G _ _ g.size 15 u v bound p.injective real inside
        (by decide) path edge)
  rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact loop hx closing.symm
  · exact loop hy closing

end W402.GrowthProgram

#print axioms W402.GrowthProgram.path_hints_exclude
