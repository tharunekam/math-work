module
public import Init
public section

namespace Erdos132.SparseMarkedAtlas

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

@[expose] def samePair {n} (i j a b : Fin n) : Prop :=
  (i=a ∧ j=b) ∨ (i=b ∧ j=a)

instance {n} (i j a b : Fin n) : Decidable (samePair i j a b) :=
  inferInstanceAs (Decidable ((i=a ∧ j=b) ∨ (i=b ∧ j=a)))

@[expose] def add {n} (G : Graph n) (a b : Fin n) : Graph n :=
  fun i j => if samePair i j a b then true else G i j

@[expose] def unpack {n : Nat} (w : Nat) : Graph n :=
  fun i j => w.testBit (n * min i.val j.val + max i.val j.val)

/-- A graph obtained from the empty graph by inserting k different, non-loop edges. -/
inductive History {n : Nat} : Nat → Graph n → Prop
  | empty : History 0 (fun _ _ => false)
  | step {k G} (old : History k G) (a b : Fin n) (ne : a≠b) (free : G a b=false) :
      History (k+1) (add G a b)

@[expose] def Relabel {n} (G H : Graph n) : Prop :=
  ∃ p : Fin n → Fin n, (∀ i j, p i=p j → i=j) ∧ ∀ i j, G i j = H (p i) (p j)

theorem relabel_refl {n} (G : Graph n) : Relabel G G :=
  ⟨id,fun _ _ h => h,fun _ _ => rfl⟩

theorem relabel_trans {n} {G H I : Graph n} (gh : Relabel G H) (hi : Relabel H I) :
    Relabel G I := by
  rcases gh with ⟨p,pinj,pe⟩
  rcases hi with ⟨q,qinj,qe⟩
  exact ⟨fun i => q (p i),fun i j h => pinj i j (qinj (p i) (p j) h),
    fun i j => (pe i j).trans (qe (p i) (p j))⟩

theorem relabel_add {n} {G H : Graph n} {p : Fin n → Fin n}
    (inj : ∀ i j, p i=p j → i=j) (edge : ∀ i j, G i j = H (p i) (p j))
    (a b : Fin n) : Relabel (add G a b) (add H (p a) (p b)) := by
  refine ⟨p,inj,?_⟩
  intro i j
  have eq {x y : Fin n} : p x=p y ↔ x=y := ⟨inj x y,congrArg p⟩
  have iff : samePair (p i) (p j) (p a) (p b) ↔ samePair i j a b := by
    simp only [samePair,eq]
  by_cases same : samePair i j a b
  · simp [add,same,iff.mpr same]
  · have no : ¬samePair (p i) (p j) (p a) (p b) := fun h => same (iff.mp h)
    simp [add,same,no,edge]

@[expose] def Closed {n : Nat} (max : Nat) (level : Nat → List Nat) : Prop :=
  ∀ k, k<max → ∀ w∈level k, ∀ a b : Fin n, a≠b → unpack w a b=false →
    ∃ next∈level (k+1), Relabel (add (unpack w) a b) (unpack next)

theorem cover {n max : Nat} {level : Nat → List Nat} (initial : 0∈level 0)
    (closed : Closed (n:=n) max level) {k : Nat} {G : Graph n}
    (h : History k G) (bound : k≤max) : ∃ w∈level k, Relabel G (unpack w) := by
  induction h with
  | empty =>
    refine ⟨0,initial,id,fun _ _ h => h,?_⟩
    intro i j
    simp [unpack]
  | @step k G h a b ne free ih =>
    rcases ih (by omega) with ⟨w,member,p,inj,edge⟩
    have ne' : p a ≠ p b := fun h => ne (inj a b h)
    have free' : unpack w (p a) (p b)=false := (edge a b).symm.trans free
    rcases closed k (by omega) w member (p a) (p b) ne' free' with ⟨next,hm,step⟩
    exact ⟨next,hm,relabel_trans (relabel_add inj edge a b) step⟩

end Erdos132.SparseMarkedAtlas
#print axioms Erdos132.SparseMarkedAtlas.cover
