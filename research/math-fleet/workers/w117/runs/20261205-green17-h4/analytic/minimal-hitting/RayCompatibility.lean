import RayShape

/-! Necessary arithmetic conditions on the four boundary parameters of a minimal counterexample. -/
namespace Green17Private
open Green17Embed12

def redCells (p d : Nat) : List Nat :=
  if p<d ∧ p+17*d<278 then [p,p+17*d] else [p]

def blueCells (p d : Nat) : List Nat :=
  List.range p ++ ((List.range 17).map (fun j => p%d+j*d)).filter (fun x => decide (x≠p))

def paired (cells : Nat → Nat → List Nat) (p d q e : Nat) : List Nat :=
  cells p d ++ (cells q e).map (fun x => 277-x)

theorem redCell_sound (r : Nat → Bool) (model : Coloring r) {p d : Nat}
    (h : HasBoundaryRow r p d) (x : Nat) (mem : x∈redCells p d) : r x=true := by
  have rp := h.2.2.2.2.1
  by_cases extra : p<d ∧ p+17*d<278
  · simp [redCells,extra] at mem
    rcases mem with a|b
    · subst x; exact rp
    · subst x; exact next_red r model h extra.1 extra.2
  · have eqn : x=p := by simpa [redCells,extra] using mem
    subst x
    exact rp

theorem blueCell_sound (r : Nat → Bool) {p d : Nat} (h : HasBoundaryRow r p d)
    (x : Nat) (mem : x∈blueCells p d) : r x=false := by
  rcases List.mem_append.mp mem with before|row
  · exact h.2.2.2.2.2.1 x (List.mem_range.mp before)
  · obtain ⟨original,ne⟩ := List.mem_filter.mp row
    have different : x≠p := of_decide_eq_true ne
    obtain ⟨j,hj,eqn⟩ := List.mem_map.mp original
    subst x
    exact h.2.2.2.2.2.2.2 j (List.mem_range.mp hj) different

theorem paired_sound (cells : Nat → Nat → List Nat) (f : Nat → Bool) (p d q e : Nat) (v : Bool)
    (left : ∀ x∈cells p d, f x=v) (right : ∀ x∈cells q e, reflect f x=v) :
    ∀ x∈paired cells p d q e, f x=v := by
  intro x hx
  rcases List.mem_append.mp hx with a|b
  · exact left x a
  · obtain ⟨i,mem,h⟩ := List.mem_map.mp b
    subst x
    exact right i mem

structure Compatible (p d q e : Nat) : Prop where
  disjoint : ∀ x, x∈paired redCells p d q e → x∈paired blueCells p d q e → False
  noRedThree : ∀ a k, 0<k → a+2*k<278 →
    a∈paired redCells p d q e → a+k∈paired redCells p d q e → a+2*k∈paired redCells p d q e → False
  noBlueSeventeen : ∀ a k, 0<k → a+16*k<278 →
    (∀ j : Nat, j<17 → a+j*k∈paired blueCells p d q e) → False
  noEndpointPair : ∀ k : Nat, 0<k → k≤139 →
    278-2*k∈paired redCells p d q e → 278-k∈paired redCells p d q e → False

theorem compatible_of_geometry (f : Nat → Bool) (model : Coloring f) {p d q e : Nat}
    (left : HasBoundaryRow f p d) (right : HasBoundaryRow (reflect f) q e)
    (block : ∀ k : Nat, 0<k → k≤139 → f (278-2*k)=true → f (278-k)=true → False) :
    Compatible p d q e := by
  have red := paired_sound redCells f p d q e true (redCell_sound f model left)
    (redCell_sound (reflect f) (reflect_model f model) right)
  have blue := paired_sound blueCells f p d q e false (blueCell_sound f left)
    (blueCell_sound (reflect f) right)
  constructor
  · intro x a b
    have aa := red x a
    rw [blue x b] at aa
    contradiction
  · intro a k pos room x y z
    exact model.free a k pos room (red _ x) (red _ y) (red _ z)
  · intro a k pos room allBlue
    obtain ⟨j,lim,yes⟩ := model.hit a k pos room
    rw [blue _ (allBlue j lim)] at yes
    contradiction
  · intro k pos room a b
    exact block k pos room (red _ a) (red _ b)

#print axioms compatible_of_geometry
end Green17Private
