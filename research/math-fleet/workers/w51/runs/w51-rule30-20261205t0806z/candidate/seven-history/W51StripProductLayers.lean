import W51StripProduct

/-! Packed finite layers for checking decision-diagram image inclusions.
A candidate explicitly identifies both successors in the preceding
layer; the depth decreases at each rule step. Dead input nodes have an
empty language and require no successor witness. -/
namespace W51.StripProductLayers
open W51.StripProduct

structure State where
  src : Nat
  dst : Nat
  left : Bool
  current : Bool
deriving DecidableEq

structure Layer where
  size : Nat
  get : Nat → State

def Proved (a b : Diagram) (k : Nat) (s : State) : Prop :=
  Inclusion a b k s.src s.dst s.left s.current

def Valid (a b : Diagram) (k : Nat) (layer : Layer) : Prop :=
  ∀ i : Fin layer.size, Proved a b k (layer.get i.val)

def succ (a b : Diagram) (s : State) (right : Bool) : State :=
  ⟨a.child s.src right,b.child s.dst (rule s.left s.current right),s.current,right⟩

def End (b : Diagram) (s : State) : Prop :=
  s.src=1 → s.dst≠0 ∧ b.child s.dst (rule s.left s.current false)=1 ∧
    b.child s.dst (rule s.left s.current true)=1

def Listed (previous : Layer) (i : Nat) (s : State) : Prop :=
  s.src=0 ∨ (i<previous.size ∧ previous.get i=s)

def Link (a b : Diagram) (previous : Layer) (s : State) (lo hi : Nat) : Prop :=
  s.src=0 ∨ (s.dst≠0 ∧ Listed previous lo (succ a b s false) ∧
    Listed previous hi (succ a b s true))

instance (b : Diagram) (s : State) : Decidable (End b s) := by
  unfold End
  infer_instance

instance (a b : Diagram) (previous : Layer) (s : State) (lo hi : Nat) :
    Decidable (Link a b previous s lo hi) := by
  unfold Link Listed
  infer_instance

theorem dead (a b : Diagram) (k dst : Nat) (l c : Bool) :
    Inclusion a b k 0 dst l c := by
  cases k with
  | zero => exact Inclusion.last (by intro impossible; contradiction)
  | succ k =>
    apply Inclusion.step
    · intro impossible; contradiction
    · intro impossible; contradiction

theorem end_sound (a b : Diagram) (s : State) (cert : End b s) : Proved a b 0 s := by
  apply Inclusion.last
  intro source
  obtain ⟨live,zero,one⟩ := cert source
  refine ⟨live,?_⟩
  intro bit
  cases bit with
  | false => exact zero
  | true => exact one

theorem listed_sound (a b : Diagram) (previous : Layer) (k i : Nat) (s : State)
    (valid : Valid a b k previous) (cert : Listed previous i s) : Proved a b k s := by
  rcases cert with empty | ⟨inside,eq⟩
  · unfold Proved
    rw [empty]
    exact dead a b k _ _ _
  · rw [←eq]
    exact valid ⟨i,inside⟩

theorem link_sound (a b : Diagram) (previous : Layer) (k : Nat) (s : State) (lo hi : Nat)
    (valid : Valid a b k previous) (cert : Link a b previous s lo hi) : Proved a b (k+1) s := by
  rcases cert with empty | ⟨live,zero,one⟩
  · unfold Proved
    rw [empty]
    exact dead a b (k+1) _ _ _
  · apply Inclusion.step (fun _ => live)
    intro _ bit
    cases bit with
    | false => exact listed_sound a b previous k lo _ valid zero
    | true => exact listed_sound a b previous k hi _ valid one

theorem first_layer (a b : Diagram) (layer : Layer)
    (cert : ∀ i : Fin layer.size, End b (layer.get i.val)) : Valid a b 0 layer :=
  fun i => end_sound a b _ (cert i)

theorem next_layer (a b : Diagram) (k : Nat) (previous layer : Layer) (links : Nat → Bool → Nat)
    (prior : Valid a b k previous)
    (cert : ∀ i : Fin layer.size, Link a b previous (layer.get i.val) (links i.val false) (links i.val true)) :
    Valid a b (k+1) layer :=
  fun i => link_sound a b previous k _ _ _ prior (cert i)

#print axioms dead
#print axioms end_sound
#print axioms listed_sound
#print axioms link_sound
#print axioms first_layer
#print axioms next_layer
end W51.StripProductLayers
