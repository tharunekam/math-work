import RayCompatibility

/-! Finite arithmetic witnesses excluding specific pairs of potential boundary progressions. -/
namespace Green17Private

inductive Obstruction where
  | collision (x : Nat)
  | redThree (a k : Nat)
  | blueSeventeen (a k : Nat)
  | endpoint (k : Nat)
  deriving Inhabited

structure BoundaryCase where
  p : Nat
  d : Nat
  q : Nat
  e : Nat
  why : Obstruction
  deriving Inhabited

def BoundaryCase.rejects (c : BoundaryCase) : Bool :=
  let red := paired redCells c.p c.d c.q c.e
  let blue := paired blueCells c.p c.d c.q c.e
  match c.why with
  | .collision x => decide (x∈red ∧ x∈blue)
  | .redThree a k => decide (0<k ∧ a+2*k<278 ∧ a∈red ∧ a+k∈red ∧ a+2*k∈red)
  | .blueSeventeen a k => decide (0<k ∧ a+16*k<278) &&
      (List.range 17).all fun j => decide (a+j*k∈blue)
  | .endpoint k => decide (0<k ∧ k≤139 ∧ 278-2*k∈red ∧ 278-k∈red)

theorem BoundaryCase.incompatible (c : BoundaryCase) (yes : c.rejects=true) :
    ¬Compatible c.p c.d c.q c.e := by
  intro ok
  obtain ⟨p,d,q,e,cert⟩ := c
  cases cert with
  | collision x =>
    have facts : x∈paired redCells p d q e ∧ x∈paired blueCells p d q e := of_decide_eq_true yes
    obtain ⟨r,b⟩ := facts
    exact ok.disjoint x r b
  | redThree a k =>
    have facts : 0<k ∧ a+2*k<278 ∧ a∈paired redCells p d q e ∧ a+k∈paired redCells p d q e ∧ a+2*k∈paired redCells p d q e := of_decide_eq_true yes
    obtain ⟨pos,lim,x,y,z⟩ := facts
    exact ok.noRedThree a k pos lim x y z
  | blueSeventeen a k =>
    change decide (0<k ∧ a+16*k<278) && (List.range 17).all (fun j => decide (a+j*k∈paired blueCells p d q e)) = true at yes
    obtain ⟨bounds,full⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨positive,room⟩ := of_decide_eq_true bounds
    apply ok.noBlueSeventeen a k positive room
    intro j lj
    exact of_decide_eq_true (List.all_eq_true.mp full j (List.mem_range.mpr lj))
  | endpoint k =>
    have facts : 0<k ∧ k≤139 ∧ 278-2*k∈paired redCells p d q e ∧ 278-k∈paired redCells p d q e := of_decide_eq_true yes
    obtain ⟨pos,lim,x,y⟩ := facts
    exact ok.noEndpointPair k pos lim x y

theorem certifies_page (cases : List BoundaryCase) (yes : cases.all BoundaryCase.rejects=true) :
    ∀ c∈cases, ¬Compatible c.p c.d c.q c.e := by
  intro c present
  exact c.incompatible (List.all_eq_true.mp yes c present)

#print axioms certifies_page
end Green17Private
